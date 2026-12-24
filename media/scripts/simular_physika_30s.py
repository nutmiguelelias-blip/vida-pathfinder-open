"""Simulacion cinematica 3D en Physika 0.2.0 (Jolt 5.7.0) para el video de 30 s.

ADVERTENCIA CIENTIFICA EXPLICITA:
Physika 0.2.0 (Jolt 5.7.0) calcula cuerpos rigidos, contactos y rotaciones en 3D
como maqueta cinematica visual. NO resuelve las ecuaciones de Einstein, horizontes
de eventos, ocultacion orbital FITS ni evolucion cuantica. Las metricas de Vaidya/
Schwarzschild, los teoremas y las cotas observacionales provienen de Lean 4 y de
los pipelines astrofisicos verificados.

Los archivos temporales .vsim se escriben en E: (evitando llenar C:/D:) y se
eliminan despues de extraer las trayectorias compactas .npz con SHA-256.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import shutil
import subprocess
import sys
from pathlib import Path

import numpy as np

PHYSIKA_DEPS = Path(r"<LOCAL_PREV_DIR>")
if PHYSIKA_DEPS.is_dir():
    sys.path.insert(0, str(PHYSIKA_DEPS))

import physika as pk  # noqa: E402

if os.name == "nt":
    try:
        import psutil
        psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
    except ImportError:
        pass
    _popen = subprocess.Popen

    def _silent(*a, **kw):
        kw["creationflags"] = kw.get("creationflags", 0) | subprocess.CREATE_NO_WINDOW
        return _popen(*a, **kw)

    subprocess.Popen = _silent

FPS = 24
TMP_ROOT = Path(r"<BACKUP_DIR>")
OUT_NPZ = Path(
    r"<PROJECT_ROOT>"
    r"\outputs\VIDA-Pathfinder-publicacion-abierta-v1\resultados\trayectorias_physika_30s.npz"
)
OUT_META = OUT_NPZ.with_name("physika_simulacion_meta.json")


def _extract_ordered(take, names_expected: list[str], n_frames: int) -> tuple[np.ndarray, np.ndarray]:
    """Extrae posiciones (F, N, 3) y cuaterniones (F, N, 4) ordenados por id."""
    pos0 = take.poses(0)
    id_map = {int(o["piece"]): o["name"] for o in take.manifest["objects"]}
    name_to_id = {v: k for k, v in id_map.items() if k in pos0}
    ids = [name_to_id[nm] for nm in names_expected]
    pos = np.empty((n_frames, len(ids), 3), dtype=np.float32)
    quat = np.empty((n_frames, len(ids), 4), dtype=np.float32)
    for f in range(n_frames):
        st = take.poses(f)
        for j, pid in enumerate(ids):
            p, q = st[pid]
            pos[f, j] = p
            quat[f, j] = q
    return pos, quat


def _dir_to_quat_z(direction: np.ndarray) -> tuple[float, float, float, float]:
    """Cuaternion unitario (x,y,z,w) que alinea +Z con direction."""
    d = direction / np.linalg.norm(direction)
    z = np.array([0.0, 0.0, 1.0])
    dot = float(np.dot(z, d))
    if dot > 0.999999:
        return (0.0, 0.0, 0.0, 1.0)
    if dot < -0.999999:
        return (1.0, 0.0, 0.0, 0.0)
    axis = np.cross(z, d)
    w = 1.0 + dot
    q = np.array([axis[0], axis[1], axis[2], w], dtype=np.float64)
    q /= np.linalg.norm(q)
    return tuple(float(v) for v in q)


def scene_act1_quantum_barrier(tmp_dir: Path) -> dict[str, np.ndarray]:
    """Acto I (144 cuadros): 32 sondas radiales salientes + 18 exteriores rebotando en r=2m.

    Para evitar colisiones entre sondas y mantener un rebote limpio sobre la cascara
    r0=2.20 m, cada sonda exterior dispone de su propia loseta tangencial estatica
    orientada hacia el centro en r0=2.20 m.
    """
    n_frames = 144
    r_shell = 2.20
    mat_bounce = pk.Material(friction=0.0, restitution=0.92, linear_damping=0.0, angular_damping=0.0)
    mat_free = pk.Material(friction=0.0, restitution=0.0, linear_damping=0.0, angular_damping=0.0)
    scene = pk.Scene(fps=FPS, gravity=(0.0, 0.0, 0.0), substeps=8, iterations=10)

    # 32 direcciones Fibonacci para sondas salientes (en capas ligeramente escalonadas en velocidad)
    out_names = []
    golden = math.pi * (3.0 - math.sqrt(5.0))
    for i in range(32):
        y = 1.0 - (2.0 * (i + 0.5) / 32.0)
        rad_xz = math.sqrt(max(0.0, 1.0 - y * y))
        th = golden * i
        d = np.array([rad_xz * math.cos(th), y, rad_xz * math.sin(th)], dtype=np.float64)
        nm = f"OUT{i:02d}"
        out_names.append(nm)
        r_start = 0.55 + 0.14 * (i % 4)
        speed = 1.35 + 0.25 * (i % 3)
        scene.sphere(
            nm, 0.08, mass=1.0,
            position=tuple(float(v) for v in d * r_start),
            velocity=tuple(float(v) for v in d * speed),
            material=mat_free,
        )

    # 18 sondas exteriores en un plano inclinado + casquete 3D que rebotan contra placas en r=2.20 m
    in_names = []
    for i in range(18):
        phi = 2.0 * math.pi * i / 18.0 + 0.17
        elev = 0.42 * math.sin(3.0 * phi)
        d = np.array([math.cos(elev) * math.cos(phi), math.sin(elev), math.cos(elev) * math.sin(phi)])
        q = _dir_to_quat_z(d)
        # Placa tangencial estatica cuya cara exterior queda en r = r_shell
        plate_thick = 0.16
        scene.box(
            f"WALL{i:02d}", (0.62, 0.62, plate_thick), mass=1.0, static=True,
            position=tuple(float(v) for v in d * (r_shell - plate_thick * 0.5)),
            orient=q,
            material=mat_bounce,
        )
        nm = f"IN{i:02d}"
        in_names.append(nm)
        r_init = 4.60 + 0.55 * (i % 3)
        speed_in = 1.65 + 0.25 * (i % 4)
        scene.sphere(
            nm, 0.09, mass=1.0,
            position=tuple(float(v) for v in d * r_init),
            velocity=tuple(float(v) for v in -d * speed_in),
            material=mat_bounce,
        )

    vsim = tmp_dir / "act1_quantum.vsim"
    take = scene.bake(vsim, frames=n_frames, threads=1)
    p_out, _ = _extract_ordered(take, out_names, n_frames)
    p_in, _ = _extract_ordered(take, in_names, n_frames)
    shutil.rmtree(vsim, ignore_errors=True)
    return {"a1_out": p_out, "a1_in": p_in, "a1_shell_r": np.array([r_shell], dtype=np.float32)}


def scene_act2_triple_wavefront(tmp_dir: Path) -> dict[str, np.ndarray]:
    """Acto II (156 cuadros): 12 fotones de un frente plano + 4 naves (Fermi, Swift, Suzaku, Wind)."""
    n_frames = 156
    mat = pk.Material(friction=0.0, restitution=0.0, linear_damping=0.0, angular_damping=0.0)
    scene = pk.Scene(fps=FPS, gravity=(0.0, 0.0, 0.0), substeps=4, iterations=6)

    # Velocidades suaves para 4 cuerpos orbitales (representacion cinematica a escala no real)
    sat_specs = [
        ("FERMI", (0.20, 1.35, 0.90), (0.14, 0.03, -0.05)),
        ("SWIFT", (-0.55, 0.85, 1.35), (0.09, -0.04, 0.07)),
        ("SUZAKU", (1.65, -0.45, -0.20), (-0.02, 0.05, 0.03)),
        ("WIND", (-4.80, -0.60, 0.30), (0.02, 0.01, -0.01)),
    ]
    sat_names = [s[0] for s in sat_specs]
    for nm, pos, vel in sat_specs:
        scene.sphere(nm, 0.14, mass=1.0, position=pos, velocity=vel, material=mat)

    # 16 sondas del frente plano viajando de izquierda (-x) hacia derecha (+x), chocando una en Tierra
    # Tierra estatica centrada en (0, 0, 0) radio 0.92
    r_earth = 0.92
    scene.sphere("EARTH", r_earth, mass=10.0, static=True, position=(0.0, 0.0, 0.0), material=pk.Material(restitution=0.0, friction=1.0))

    wave_names = []
    for i in range(16):
        z = -1.65 + (3.30 * i / 15.0)
        y = 0.55 * math.sin(i * 0.9)
        nm = f"WF{i:02d}"
        wave_names.append(nm)
        scene.sphere(nm, 0.05, mass=0.5, position=(-6.8, y, z), velocity=(2.65, 0.0, 0.0), material=mat)

    vsim = tmp_dir / "act2_triple.vsim"
    take = scene.bake(vsim, frames=n_frames, threads=1)
    p_sat, q_sat = _extract_ordered(take, sat_names, n_frames)
    p_wf, _ = _extract_ordered(take, wave_names, n_frames)
    shutil.rmtree(vsim, ignore_errors=True)
    return {"a2_sats": p_sat, "a2_sats_q": q_sat, "a2_wf": p_wf, "a2_earth_r": np.array([r_earth], dtype=np.float32)}


def scene_act3_kerr_rotors(tmp_dir: Path) -> dict[str, np.ndarray]:
    """Acto III (144 cuadros): 28 rotores/particulas en dos anillos contrarrotativos (cuaterniones reales)."""
    n_frames = 144
    mat = pk.Material(friction=0.0, restitution=0.0, angular_damping=0.0, linear_damping=0.0)
    scene = pk.Scene(fps=FPS, gravity=(0.0, 0.0, 0.0), substeps=8, iterations=10)
    names = []
    for i in range(28):
        nm = f"ROT{i:02d}"
        names.append(nm)
        side = -1.0 if i < 14 else 1.0
        k = i % 14
        r_ring = 1.45 if k < 7 else 2.25
        ang = 2.0 * math.pi * (k % 7) / 7.0
        # Rotores centrados en su carril x para que Physika integre sus cuaterniones reales sin colisionar
        wx = 0.0
        wy = side * (1.25 + 0.14 * (k % 7))
        wz = 0.25 * side
        scene.sphere(
            nm, 0.22, mass=1.0,
            position=(float(i * 1.2 - 16.2), 0.0, 0.0),
            orient=(0.0, 0.0, 0.0, 1.0),
            angular_velocity=(wx, wy, wz),
            material=mat,
        )
    vsim = tmp_dir / "act3_rotors.vsim"
    take = scene.bake(vsim, frames=n_frames, threads=1)
    _, q_rot = _extract_ordered(take, names, n_frames)
    shutil.rmtree(vsim, ignore_errors=True)
    return {"a3_quat": q_rot}


def scene_act4_echo_cavity(tmp_dir: Path) -> dict[str, np.ndarray]:
    """Acto IV (144 cuadros): cavidad con rebotes (gamma > 0) vs absorcion pura (gamma = 0)."""
    n_frames = 144
    mat_echo = pk.Material(friction=0.0, restitution=0.80, linear_damping=0.0, angular_damping=0.0)
    mat_gr = pk.Material(friction=0.0, restitution=0.0, linear_damping=0.98, angular_damping=0.0)
    scene = pk.Scene(fps=FPS, gravity=(0.0, 0.0, 0.0), substeps=8, iterations=12)

    # Carriles de ecos amortiguados (8 sondas, x en [-2.4, 2.4])
    echo_names = []
    scene.box("ECHO_L", (0.20, 4.0, 4.0), mass=10.0, static=True, position=(-2.65, 2.0, 0.0), material=mat_echo)
    scene.box("ECHO_R", (0.20, 4.0, 4.0), mass=10.0, static=True, position=(2.65, 2.0, 0.0), material=mat_echo)
    for i in range(8):
        nm = f"EC{i:02d}"
        echo_names.append(nm)
        y = 0.75 + 0.35 * i
        z = -0.35 + 0.10 * i
        vx = 6.20 + 0.45 * i
        scene.sphere(nm, 0.09, mass=1.0, position=(-2.10, y, z), velocity=(vx, 0.0, 0.0), material=mat_echo)

    # Carriles de absorcion pura GR (8 sondas detenidas suavemente en el horizonte x=0, sin rebote)
    gr_names = []
    scene.box("GR_WALL", (0.20, 4.0, 4.0), mass=10.0, static=True, position=(0.15, -2.0, 0.0), material=mat_gr)
    for i in range(8):
        nm = f"GR{i:02d}"
        gr_names.append(nm)
        y = -3.25 + 0.35 * i
        z = -0.35 + 0.10 * i
        vx = 4.60 + 0.35 * i
        scene.sphere(nm, 0.09, mass=1.0, position=(-2.20, y, z), velocity=(vx, 0.0, 0.0), material=mat_gr)

    vsim = tmp_dir / "act4_echo.vsim"
    take = scene.bake(vsim, frames=n_frames, threads=1)
    p_echo, _ = _extract_ordered(take, echo_names, n_frames)
    p_gr, _ = _extract_ordered(take, gr_names, n_frames)
    shutil.rmtree(vsim, ignore_errors=True)
    return {"a4_echo": p_echo, "a4_gr": p_gr}


def scene_act5_constellation(tmp_dir: Path) -> dict[str, np.ndarray]:
    """Acto V (132 cuadros): 21 nodos (suites verificadas) convergiendo hacia un anillo de cierre."""
    n_frames = 132
    mat = pk.Material(friction=0.0, restitution=0.0, linear_damping=0.42, angular_damping=0.0)
    scene = pk.Scene(fps=FPS, gravity=(0.0, 0.0, 0.0), substeps=4, iterations=6)
    names = []
    r_target = 2.15
    for i in range(21):
        nm = f"NODE{i:02d}"
        names.append(nm)
        ang = 2.0 * math.pi * i / 21.0
        target = np.array([r_target * math.cos(ang), r_target * math.sin(ang) * 0.65, r_target * math.sin(ang) * 0.76])
        start = target * (1.85 + 0.25 * (i % 3)) + np.array([0.0, 0.55 * math.sin(i * 1.7), -0.45 * math.cos(i * 1.3)])
        # Velocidad inicial apuntando hacia target; el amortiguamiento frena suavemente cerca del anillo
        vel = (target - start) * 0.85
        scene.sphere(nm, 0.11, mass=1.0, position=tuple(float(v) for v in start), velocity=tuple(float(v) for v in vel), material=mat)

    vsim = tmp_dir / "act5_nodes.vsim"
    take = scene.bake(vsim, frames=n_frames, threads=1)
    p_nodes, _ = _extract_ordered(take, names, n_frames)
    shutil.rmtree(vsim, ignore_errors=True)
    return {"a5_nodes": p_nodes}


def main() -> None:
    TMP_ROOT.mkdir(parents=True, exist_ok=True)
    OUT_NPZ.parent.mkdir(parents=True, exist_ok=True)
    arrays: dict[str, np.ndarray] = {}
    arrays.update(scene_act1_quantum_barrier(TMP_ROOT))
    print("OK Acto I (VIDA Quantum barrier)", arrays["a1_out"].shape, arrays["a1_in"].shape, flush=True)
    arrays.update(scene_act2_triple_wavefront(TMP_ROOT))
    print("OK Acto II (triple wavefront)", arrays["a2_sats"].shape, arrays["a2_wf"].shape, flush=True)
    arrays.update(scene_act3_kerr_rotors(TMP_ROOT))
    print("OK Acto III (Kerr rotors)", arrays["a3_quat"].shape, flush=True)
    arrays.update(scene_act4_echo_cavity(TMP_ROOT))
    print("OK Acto IV (echo cavity vs GR)", arrays["a4_echo"].shape, arrays["a4_gr"].shape, flush=True)
    arrays.update(scene_act5_constellation(TMP_ROOT))
    print("OK Acto V (21 nodes)", arrays["a5_nodes"].shape, flush=True)

    np.savez_compressed(OUT_NPZ, **arrays)
    sha = hashlib.sha256(OUT_NPZ.read_bytes()).hexdigest()
    # Verificar bounce real en Acto I (las sondas exteriores deben invertir signo radial dr/dt)
    r_in = np.linalg.norm(arrays["a1_in"], axis=-1)
    rebounded = int(np.sum((r_in.min(axis=0) >= 2.15) & (r_in[-1] > r_in.min(axis=0) + 0.2)))
    # Verificar rebotes en Acto IV (cambios de signo en vx)
    vx_echo = np.diff(arrays["a4_echo"][:, :, 0], axis=0)
    bounces = int(np.sum((vx_echo[:-1] * vx_echo[1:]) < 0))
    vx_gr_end = float(np.max(np.abs(np.diff(arrays["a4_gr"][-5:, :, 0], axis=0))))

    meta = {
        "motor": "Physika 0.2.0 (Jolt 5.7.0)",
        "advertencia": "Maqueta cinematica clasica de cuerpos rigidos; no resuelve relatividad general ni mecanica cuantica.",
        "fps": FPS,
        "cuadros_totales": 720,
        "duracion_s": 30.0,
        "archivo_npz": OUT_NPZ.name,
        "bytes_npz": OUT_NPZ.stat().st_size,
        "sha256_npz": sha,
        "controles_fisicos_maqueta": {
            "act1_sondas_salientes": int(arrays["a1_out"].shape[1]),
            "act1_sondas_exteriores_rebotadas": f"{rebounded}/18",
            "act1_radio_min_exterior_m": float(r_in.min()),
            "act3_rotores_cuaterniones": int(arrays["a3_quat"].shape[1]),
            "act4_cambios_sentido_cavidad": bounces,
            "act4_max_dx_final_absorcion_gr_m": vx_gr_end,
            "act5_nodos_suites": int(arrays["a5_nodes"].shape[1]),
        },
    }
    OUT_META.write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    shutil.rmtree(TMP_ROOT, ignore_errors=True)
    print(json.dumps(meta, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
