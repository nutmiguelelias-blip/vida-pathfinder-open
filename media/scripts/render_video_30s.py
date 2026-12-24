"""Render cinematografico v2 — 30.000 s (720 cuadros, 1920x1080, 24 fps).

Mejoras aplicadas tras la inspeccion visual de la hoja de contacto v1 y la
direccion de camara/composicion del agente GPT-6.3 (`propuesta_gpt63_escenas.md`):
- Banda inferior estructurada de 300 px (y=780..1080): titulo/subtitulo limpio
  a la izquierda (x=72..788) y tarjeta translucida Lean 4 a la derecha
  (x=824..1848), dejando el 72 % superior (y=0..780) totalmente despejado para
  las maquetas cinematicas 3D de Physika 0.2.0 (Jolt 5.7.0).
- Renderizado de simbolos matematicos Unicode de Lean 4 con fallback automatico
  a Segoe UI Symbol (`seguisym.ttf`) por caracter para cero cuadritos/tofu.
- Encuadres ajustados:
  * Acto I: radio de camara mas amplio (10.4) para que las 32+18 sondas nunca
    salgan del marco ni rocen los bordes.
  * Acto II: Tierra con sombra conica limpia, Swift/BAT separado del disco,
    frente plano detras de Konus-Wind sin tapar su etiqueta.
  * Acto III: particulas de rotores Physika bien centradas y curva XRT despejada
    a la derecha.
  * Acto IV: cavidad superior (rebotes Physika) y absorcion pura GR compactadas
    dentro del bloque izquierdo (x=96..1130, y=135..710), sin cruzar el titulo;
    perfil real GW150914-v3 nítido a la derecha (x=1210..1830).
  * Acto V: los 21 nodos convergen sobre un anillo limpio de radio 2.15 m
    rodeando el sello central `21/21 SUITES` sin colapsar sobre el texto.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import subprocess
from functools import lru_cache
from pathlib import Path

import numpy as np
from PIL import Image, ImageChops, ImageDraw, ImageFilter, ImageFont

W, H = 1920, 1080
FPS = 24
TOTAL_FRAMES = 720

BG = (4, 6, 12)
BAND_BG = (7, 11, 20)
INK = (247, 241, 222)
DUST = (169, 186, 196)
LIGHT = (154, 237, 221)
TEAL = (78, 181, 178)
BLUE = (55, 90, 116)
FAINT = (36, 49, 64)
AMBER = (255, 187, 104)
ORANGE = (249, 121, 61)
PEACH = (255, 216, 171)
ROSE = (232, 112, 104)

SYN_KW = (154, 237, 221)
SYN_TYPE = (255, 187, 104)
SYN_ID = (242, 238, 226)
SYN_SYM = (140, 174, 196)

OUT_DIR = Path(
    r"<PROJECT_ROOT>"
    r"\outputs\VIDA-Pathfinder-publicacion-abierta-v1"
)
NPZ_PATH = OUT_DIR / "resultados/trayectorias_physika_30s.npz"
PILOT_GW_PATH = Path(
    r"<PROJECT_ROOT>"
    r"\outputs\VIDA-Pathfinder-ecos-gw-01\resultados\CALIBRACION_PILOTO_GW150914.json"
)
MP4_PATH = OUT_DIR / "video/VIDA-Pathfinder-Quantum-30s.mp4"
SRT_PATH = OUT_DIR / "video/VIDA-Pathfinder-Quantum-30s.srt"
CONTACT_PATH = OUT_DIR / "figuras/hoja_contacto_video_30s.png"
META_RENDER_PATH = OUT_DIR / "resultados/video_render_meta.json"

ACTS = [
    (0, 144, "01 / VIDA QUANTUM"),
    (144, 300, "02 / CORTE TRIPLE · ATFUNCTIONS"),
    (300, 444, "03 / SWIFT/XRT · GWTC"),
    (444, 588, "04 / ECOS POST-HORIZONTE"),
    (588, 720, "05 / PROTOCOLO DESTINO"),
]

ACT_COPY = [
    {
        "title": "¿Qué huellas observables dejaría un agujero blanco?",
        "sub": "En Vaidya saliente la luz escapa; ningún aviso exterior cruza hacia adentro.",
        "status": "Teorema condicional · Physika 0.2.0: analogía mecánica ilustrativa",
        "top_tag": "PHYSIKA 0.2.0 · ANALOGÍA MECÁNICA ILUSTRATIVA",
        "lean_file": "VidaQuantumCompleta.lean",
        "lean_lines": [
            "theorem clic_exterior_no_llega",
            "  (detector : 2*m a ≤ r a) (hr : 0 < r b)",
            "  (blanca : 0 < exterior (r b) ∧ 0 < interiorLuz (m b) (r b)) :",
            "  ¬ Blanca.tramo r m a b",
        ],
    },
    {
        "title": "127 ráfagas visibles.\nNingún corte abrupto.",
        "sub": "GRB 060614 oculto tras la Tierra (−42,11°). 70/70 demoras siguen el vuelo de la luz.",
        "status": "Fermi/GBM · Swift/BAT · Konus-Wind · Suzaku/WAM (python-atFunctions)",
        "top_tag": "MAQUETA ORBITAL · ISAS/JAXA PYTHON-ATFUNCTIONS",
        "lean_file": "CorteTriple.lean",
        "lean_lines": [
            "theorem cancela_emision_triple",
            "  (e bA bB bC ηA ηB ηC : ℝ) :",
            "  llegada e bA ηA - llegada e bB ηB =",
            "    (bB - bA) + (ηA - ηB)",
        ],
    },
    {
        "title": "El motor sigue encendido.\n339 fusiones evaluadas.",
        "sub": "49/55 fuentes persisten en rayos X (>10³ s). 339/339 cumplen ρ < 1 (espín inicial nulo).",
        "status": "Swift/XRT (UKSSDC) · LVK/GWOSC GWTC · Analogía de rotores Physika",
        "top_tag": "PHYSIKA 0.2.0 · CUATERNIONES ILUSTRATIVOS",
        "lean_file": "Nivel45Blanco.lean",
        "lean_lines": [
            "theorem supervivencia_xrt_niega_cese_bolometrico",
            "  (G X : ℝ) (hG : G = 0) (hX : 0 < X) :",
            "  0 < G + X ∧ G + X ≠ 0",
        ],
    },
    {
        "title": "16 fusiones estudiadas.\nNingún eco bilateral.",
        "sub": "Inyecciones: 8/8 en 5B y 5/8 fuertes en 5C. Reales: 0/16 bilaterales (1 alerta L1, p=0,015).",
        "status": "LIGO/Virgo (GWOSC) · Cavidad Physika (analogía) vs. perfil GW150914-v3",
        "top_tag": "ANALOGÍA PHYSIKA VS. PERFIL REAL GW150914-V3",
        "lean_file": "EcosHorizonte.lean",
        "lean_lines": [
            "theorem absorcion_pura_sin_ecos",
            "  (K : ℕ) (γ : ℝ) (hγ : γ = 0) :",
            "  (∀ k : ℕ, 1 ≤ k → γ ^ k = 0) ∧",
            "  ∑ k ∈ Finset.range (K + 1), (γ ^ 2) ^ k = 1",
        ],
    },
    {
        "title": "42 hipótesis. 168 declaraciones\nverificadas en Lean 4.",
        "sub": "24 cumplen · 12 fallan · 4 indet. · 2 corregidas · 0 candidatos confirmados.",
        "status": "Miguel Elías Flores (México) · GitHub · Zenodo · Revisión abierta",
        "top_tag": "CIENCIA ABIERTA · 0 AGUJEROS BLANCOS CONFIRMADOS",
        "lean_file": "StackingEcos.lean",
        "lean_lines": [
            "theorem no_identificabilidad_global_por_pila_nula",
            "  (hobs : obs t₁ = obs t₂) (hP₁ : P t₁) (hP₂ : ¬ P t₂) :",
            "  ¬ ∃ dec : β → Bool,",
            "    ∀ t : α, dec (obs t) = true ↔ P t",
        ],
    },
]

KEYWORDS = {"theorem", "∀", "∃", "¬", "∧", "↔", "≤", "≠", "∈"}
TYPES = {"ℝ", "ℕ", "Bool", "Blanca.tramo", "exterior", "interiorLuz", "Finset.range"}
# Caracteres matematicos que Consolas de Windows suele carecer -> usar seguisym.ttf
SYM_FALLBACK = set("ℝℕ∑∈∀∃↔∧≤≠¬ηθγρλ₁₂⁰¹²³⁴⁵⁶⁷⁸⁹")


@lru_cache(128)
def font(size: int, face: str = "normal") -> ImageFont.FreeTypeFont:
    slots = {
        "title": ["georgia", "DejaVuSerif"],
        "normal": ["segoeui", "DejaVuSans"],
        "strong": ["seguisb", "DejaVuSans-Bold"],
        "mono": ["consola", "DejaVuSansMono"],
        "bold": ["consolab", "DejaVuSansMono-Bold"],
        "sym": ["seguisym", "cambria", "DejaVuSans"],
    }
    win = Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts"
    for nm in slots[face]:
        p = win / (nm + ".ttf")
        if p.is_file():
            return ImageFont.truetype(str(p), size)
        p_ttc = win / (nm + ".ttc")
        if p_ttc.is_file():
            return ImageFont.truetype(str(p_ttc), size)
    raise FileNotFoundError(face)


def sstep(x: float) -> float:
    x = max(0.0, min(1.0, x))
    return x * x * (3.0 - 2.0 * x)


def ease_out(x: float) -> float:
    x = max(0.0, min(1.0, x))
    return 1.0 - (1.0 - x) ** 3


def mix(a: tuple[int, int, int], b: tuple[int, int, int], t: float) -> tuple[int, int, int]:
    t = max(0.0, min(1.0, t))
    return tuple(int(round(a[i] * (1.0 - t) + b[i] * t)) for i in range(3))


def make_background() -> tuple[Image.Image, np.ndarray]:
    """Espacio profundo (4, 6, 12) con sutil nebulosa radial y estrellas fijas/paralaje."""
    yy, xx = np.mgrid[0:H, 0:W].astype(np.float32)
    nx = (xx - W * 0.50) / (W * 0.55)
    ny = (yy - 390.0) / 480.0
    r2 = nx * nx + ny * ny
    neb1 = np.exp(-r2 * 1.40)
    neb2 = np.exp(-((nx + 0.42) ** 2 + (ny - 0.14) ** 2) * 2.6)
    neb3 = np.exp(-((nx - 0.42) ** 2 + (ny + 0.06) ** 2) * 2.9)
    rgb = np.empty((H, W, 3), dtype=np.float32)
    rgb[:, :, 0] = BG[0] + 10.0 * neb1 + 18.0 * neb2 + 6.0 * neb3
    rgb[:, :, 1] = BG[1] + 18.0 * neb1 + 11.0 * neb2 + 20.0 * neb3
    rgb[:, :, 2] = BG[2] + 32.0 * neb1 + 14.0 * neb2 + 28.0 * neb3
    vig = np.clip(1.0 - 0.34 * nx * nx - 0.32 * ((yy - 390.0) / 620.0) ** 2, 0.45, 1.0)
    rgb *= vig[:, :, None]
    rng = np.random.default_rng(20261224)
    n_stars = 240
    stars = np.column_stack([
        rng.uniform(0.0, W, n_stars),
        rng.uniform(0.0, 770.0, n_stars),
        rng.uniform(0.35, 1.80, n_stars),
        rng.uniform(0.24, 0.85, n_stars),
        rng.integers(0, 3, n_stars),
    ])
    return Image.fromarray(np.clip(rgb, 0, 255).astype(np.uint8)), stars


def look_at_matrix(cam_pos: np.ndarray, target: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    up = np.array([0.0, 1.0, 0.0], dtype=np.float64)
    fwd = target - cam_pos
    fwd /= np.linalg.norm(fwd)
    right = np.cross(fwd, up)
    n_r = np.linalg.norm(right)
    right = np.array([1.0, 0.0, 0.0]) if n_r < 1e-6 else right / n_r
    up_o = np.cross(right, fwd)
    return right, up_o, fwd


def project_points(
    pts: np.ndarray,
    cam_pos: np.ndarray,
    target: np.ndarray,
    fov_deg: float = 36.0,
    cx: float = 960.0,
    cy: float = 405.0,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    right, up_o, fwd = look_at_matrix(cam_pos, target)
    d = pts - cam_pos[None, :]
    x = d @ right
    y = d @ up_o
    z = d @ fwd
    f_len = (780.0 * 0.5) / math.tan(math.radians(fov_deg) * 0.5)
    z_safe = np.maximum(z, 0.20)
    return cx + f_len * (x / z_safe), cy - f_len * (y / z_safe), z


def rotate_vec_by_quat(v: np.ndarray, q: np.ndarray) -> np.ndarray:
    u = q[:3]
    s = q[3]
    return v + 2.0 * np.cross(u, np.cross(u, v) + s * v)


def apply_bloom(base: Image.Image, glow_layer: Image.Image, strength: float = 0.85) -> Image.Image:
    w, h = base.size
    small = glow_layer.resize((w // 4, h // 4), Image.Resampling.BILINEAR)
    b1 = small.filter(ImageFilter.GaussianBlur(3.0))
    b2 = small.filter(ImageFilter.GaussianBlur(10.5))
    bloom_s = Image.blend(b1, b2, 0.50)
    bloom = bloom_s.resize((w, h), Image.Resampling.BILINEAR)
    if strength < 1.0:
        lut = [min(255, int(i * strength)) for i in range(256)] * 3
        bloom = bloom.point(lut)
    return ImageChops.screen(ImageChops.screen(base, glow_layer), bloom)


def draw_safe_text(
    draw: ImageDraw.ImageDraw,
    x: float,
    y: float,
    text: str,
    size: int,
    color: tuple[int, int, int],
    face: str = "normal",
    anchor: str = "lt",
    maxw: int | None = None,
    shadow: bool = False,
) -> tuple[int, int, int, int]:
    fnt = font(size, face)
    if maxw is not None:
        while size > 12 and fnt.getlength(text) > maxw:
            size -= 1
            fnt = font(size, face)
    bbox = draw.textbbox((int(x), int(y)), text, font=fnt, anchor=anchor)
    assert bbox[0] >= 24 and bbox[1] >= 16 and bbox[2] <= W - 24 and bbox[3] <= H - 14, (
        f"Texto fuera de margen: {text!r} -> {bbox}"
    )
    if shadow:
        draw.text((int(x) + 1, int(y) + 2), text, font=fnt, fill=(2, 3, 7), anchor=anchor)
    draw.text((int(x), int(y)), text, font=fnt, fill=color, anchor=anchor)
    return bbox


def draw_multiline_title(draw: ImageDraw.ImageDraw, x: int, y: int, text: str, size: int, color: tuple[int, int, int], maxw: int, line_h: int) -> None:
    lines = text.split("\n")
    if len(lines) == 1:
        words = text.split(" ")
        cur = ""
        built = []
        fnt = font(size, "title")
        for w in words:
            cand = (cur + " " + w).strip()
            if fnt.getlength(cand) <= maxw or not cur:
                cur = cand
            else:
                built.append(cur)
                cur = w
        if cur:
            built.append(cur)
        lines = built[:2]
    for k, ln in enumerate(lines):
        draw_safe_text(draw, x, y + k * line_h, ln, size, color, "title", maxw=maxw)


def draw_wrapped_text(draw: ImageDraw.ImageDraw, x: int, y: int, text: str, size: int, color: tuple[int, int, int], maxw: int, line_h: int) -> None:
    fnt = font(size, "normal")
    words = text.split(" ")
    cur = ""
    built = []
    for w in words:
        cand = (cur + " " + w).strip()
        if fnt.getlength(cand) <= maxw or not cur:
            cur = cand
        else:
            built.append(cur)
            cur = w
    if cur:
        built.append(cur)
    for k, ln in enumerate(built[:3]):
        draw_safe_text(draw, x, y + k * line_h, ln, size, color, "normal", maxw=maxw)


def draw_stars(d_base: ImageDraw.ImageDraw, stars: np.ndarray, t: float) -> None:
    tints = [(210, 224, 240), (247, 232, 200), (154, 224, 218)]
    for sx, sy, rad, alp, ti in stars:
        px = (sx - t * (1.4 + rad * 2.0)) % W
        tw = 0.72 + 0.28 * math.sin(t * (1.2 + rad) + sx * 0.1)
        col = tuple(int(c * alp * tw * 0.62) for c in tints[int(ti)])
        if rad < 1.0:
            d_base.point((int(px), int(sy)), fill=col)
        else:
            r = rad * 0.85
            d_base.ellipse((px - r, sy - r, px + r, sy + r), fill=col)


def draw_ring_3d(
    d_glow: ImageDraw.ImageDraw,
    center: np.ndarray,
    radius: float,
    tilt_x: float,
    tilt_z: float,
    cam_pos: np.ndarray,
    target: np.ndarray,
    color: tuple[int, int, int],
    width: int = 2,
    n: int = 96,
    fov: float = 36.0,
    cy: float = 405.0,
) -> None:
    ang = np.linspace(0.0, 2.0 * math.pi, n, endpoint=False)
    cx_p = radius * np.cos(ang)
    cz_p = radius * np.sin(ang)
    cy_p = np.zeros_like(ang)
    y1 = cy_p * math.cos(tilt_x) - cz_p * math.sin(tilt_x)
    z1 = cy_p * math.sin(tilt_x) + cz_p * math.cos(tilt_x)
    x2 = cx_p * math.cos(tilt_z) - y1 * math.sin(tilt_z)
    y2 = cx_p * math.sin(tilt_z) + y1 * math.cos(tilt_z)
    pts = center[None, :] + np.column_stack([x2, y2, z1])
    sx, sy, _ = project_points(pts, cam_pos, target, fov_deg=fov, cy=cy)
    poly = [(float(sx[i]), float(sy[i])) for i in range(n)] + [(float(sx[0]), float(sy[0]))]
    d_glow.line(poly, fill=color, width=width, joint="curve")


def draw_lean_line_unicode(
    draw: ImageDraw.ImageDraw,
    x: int,
    y: int,
    visible_text: str,
    size: int = 18,
    cursor_on: bool = False,
) -> None:
    """Dibuja codigo Lean 4 con resaltado sintactico y fallback real a seguisym.ttf."""
    f_mono = font(size, "mono")
    f_sym = font(size, "sym")
    cur_x = float(x)

    # Primero tokenizar para asignar color semantico
    i = 0
    n = len(visible_text)
    while i < n:
        if visible_text[i].isspace():
            ch = visible_text[i]
            cur_x += f_mono.getlength(ch)
            i += 1
            continue
        j = i
        while j < n and not visible_text[j].isspace() and visible_text[j] not in "():,":
            j += 1
        if j == i:
            tok = visible_text[i]
            col = SYN_SYM
            j += 1
        else:
            tok = visible_text[i:j]
            if tok in KEYWORDS:
                col = SYN_KW
            elif tok in TYPES or tok.startswith("Blanca."):
                col = SYN_TYPE
            else:
                col = SYN_ID

        # Dibujar tramos ASCII nativos con Consolas (espaciado exacto) y simbolos con Segoe UI Symbol
        buf = ""
        buf_sym = False
        for ch in tok + "\0":
            is_s = ch in SYM_FALLBACK
            if ch == "\0" or (buf and is_s != buf_sym):
                if buf:
                    f_use = f_sym if buf_sym else f_mono
                    dy = -2 if (buf_sym and any(c in "ℝℕ∑" for c in buf)) else 0
                    draw.text((cur_x, y + dy), buf, font=f_use, fill=col, anchor="lt")
                    cur_x += f_use.getlength(buf)
                buf = "" if ch == "\0" else ch
                buf_sym = is_s
            else:
                buf += ch
        i = j

    if cursor_on:
        draw.rectangle((cur_x + 2, y + 3, cur_x + 10, y + 19), fill=LIGHT)


def draw_hud_overlay(frame: Image.Image, act_idx: int, lf: int, act_len: int, gf: int) -> None:
    """Banda inferior estructurada (y=780..1080): narrativa izq + Lean 4 der."""
    copy = ACT_COPY[act_idx]
    t_in = ease_out(lf / 12.0)
    vis = min(t_in, 1.0 - sstep((lf - (act_len - 10)) / 10.0) if lf >= act_len - 10 else 1.0)

    overlay = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    od = ImageDraw.Draw(overlay)

    # Banda inferior oscura ligeramente elevada (deja intacto y=0..780)
    od.rectangle((0, 780, W, H), fill=(*BAND_BG, 238))
    od.line([(72, 779), (W - 72, 779)], fill=(154, 237, 221, 70), width=1)

    # Barra de progreso sutil sobre la linea divisoria
    prog = (gf + 1) / TOTAL_FRAMES
    od.line([(72, 779), (72 + (W - 144) * prog, 779)], fill=(154, 237, 221, 215), width=2)

    # Tarjeta Lean 4 derecha (x=824..1848, y=798..1056)
    cx0, cy0, cx1, cy1 = 824, 798, 1848, 1056
    od.rounded_rectangle(
        (cx0, cy0, cx1, cy1),
        radius=12,
        fill=(10, 16, 28, int(232 * max(0.45, vis))),
        outline=(110, 190, 182, int(118 * vis)),
        width=1,
    )
    od.rectangle((cx0, cy0 + 16, cx0 + 4, cy1 - 16), fill=(154, 237, 221, int(225 * vis)))

    frame.paste(Image.alpha_composite(frame.convert("RGBA"), overlay).convert("RGB"))
    d = ImageDraw.Draw(frame)

    # Cabecera superior minimalista (una sola linea limpia)
    draw_safe_text(d, 72, 34, f"{ACTS[act_idx][2]}", 17, mix(BG, LIGHT, vis), "bold")
    draw_safe_text(d, W - 72, 34, f"{copy['top_tag']}   ·   {gf / FPS:04.1f} s / 30,0 s", 15, mix(BG, DUST, vis), "mono", anchor="rt")

    # Bloque narrativo inferior izquierdo (x=72..788)
    draw_multiline_title(d, 72, 808, copy["title"], 38, mix(BG, INK, vis), maxw=716, line_h=45)
    draw_wrapped_text(d, 74, 916, copy["sub"], 21, mix(BG, DUST, vis), maxw=714, line_h=28)
    draw_safe_text(d, 74, 1018, copy["status"], 15, mix(BG, AMBER, vis), "mono", maxw=714)

    # Encabezado y pie de la tarjeta Lean 4
    draw_safe_text(d, cx0 + 26, cy0 + 16, "LEAN 4  ·  TEOREMA CONDICIONAL", 15, mix(BG, LIGHT, vis), "bold")
    draw_safe_text(d, cx1 - 24, cy0 + 16, copy["lean_file"], 15, mix(BG, DUST, vis), "mono", anchor="rt")
    draw_safe_text(d, cx0 + 26, cy1 - 30, "v4.37.0-rc1  ·  #print axioms verificado", 15, mix(BG, DUST, vis), "mono")
    draw_safe_text(d, cx1 - 24, cy1 - 30, "0 sorryAx", 15, mix(BG, LIGHT, vis), "bold", anchor="rt")

    # Escritura progresiva en vivo del teorema real
    lines = copy["lean_lines"]
    full_chars = sum(len(ln) for ln in lines)
    type_frac = min(1.0, max(0.0, (lf - 3) / max(30.0, act_len * 0.52)))
    rem = int(round(full_chars * type_frac))
    cur_placed = False
    for k, ln in enumerate(lines):
        ly = cy0 + 58 + k * 34
        if rem <= 0 and k > 0:
            break
        vis_ln = ln[: max(0, rem)]
        is_cur = (type_frac < 1.0) and (rem <= len(ln)) and not cur_placed and ((lf // 4) % 2 == 0)
        if is_cur:
            cur_placed = True
        draw_lean_line_unicode(d, cx0 + 26, ly, vis_ln, size=18, cursor_on=is_cur)
        rem -= len(ln)


def render_act1(base: Image.Image, glow: Image.Image, data: dict, lf: int) -> None:
    """Acto I: 32 sondas radiales salientes + 18 exteriores rebotando en r=2.20 m."""
    t = lf / 143.0
    ang = 0.35 + t * 1.15
    cam = np.array([12.2 * math.cos(ang), 3.1 + 0.7 * math.sin(t * math.pi), 12.2 * math.sin(ang)])
    target = np.array([0.0, 0.0, 0.0])
    d_b = ImageDraw.Draw(base)
    d_g = ImageDraw.Draw(glow)

    r_sh = float(data["a1_shell_r"][0])
    for tilt_x, tilt_z, col, w in [
        (0.0, 0.0, (96, 186, 180), 2),
        (math.pi * 0.5, 0.0, (62, 122, 140), 1),
        (math.pi * 0.5, math.pi * 0.5, (62, 122, 140), 1),
        (0.62, 0.44, (144, 218, 206), 1),
    ]:
        draw_ring_3d(d_g, np.zeros(3), r_sh, tilt_x, tilt_z, cam, target, col, w, fov=36.0, cy=405.0)

    sx0, sy0, _ = project_points(np.zeros((1, 3)), cam, target, fov_deg=36.0, cy=405.0)
    cx0, cy0 = float(sx0[0]), float(sy0[0])
    for rr, col in [(60, (34, 96, 102)), (34, (92, 198, 190)), (16, (226, 248, 240))]:
        d_g.ellipse((cx0 - rr, cy0 - rr, cx0 + rr, cy0 + rr), fill=col)

    p_out = data["a1_out"]
    t0 = max(0, lf - 14)
    sx_o, sy_o, _ = project_points(p_out[lf], cam, target, fov_deg=36.0, cy=405.0)
    for i in range(p_out.shape[1]):
        hist = p_out[t0 : lf + 1, i, :]
        hsx, hsy, _ = project_points(hist, cam, target, fov_deg=36.0, cy=405.0)
        if len(hsx) > 1:
            d_g.line([(float(hsx[k]), float(hsy[k])) for k in range(len(hsx))], fill=TEAL, width=2)
        d_g.ellipse((sx_o[i] - 5, sy_o[i] - 5, sx_o[i] + 5, sy_o[i] + 5), fill=LIGHT)
        d_b.ellipse((sx_o[i] - 2.5, sy_o[i] - 2.5, sx_o[i] + 2.5, sy_o[i] + 2.5), fill=INK)

    p_in = data["a1_in"]
    t0_i = max(0, lf - 18)
    sx_i, sy_i, _ = project_points(p_in[lf], cam, target, fov_deg=36.0, cy=405.0)
    for i in range(p_in.shape[1]):
        hist = p_in[t0_i : lf + 1, i, :]
        hsx, hsy, _ = project_points(hist, cam, target, fov_deg=36.0, cy=405.0)
        if len(hsx) > 1:
            d_g.line([(float(hsx[k]), float(hsy[k])) for k in range(len(hsx))], fill=ORANGE, width=2)
        d_g.ellipse((sx_i[i] - 5.5, sy_i[i] - 5.5, sx_i[i] + 5.5, sy_i[i] + 5.5), fill=AMBER)
        d_b.ellipse((sx_i[i] - 2.8, sy_i[i] - 2.8, sx_i[i] + 2.8, sy_i[i] + 2.8), fill=PEACH)

    draw_safe_text(d_b, 96, 720, "32 sondas radiales salientes (θ₊ > 0, θ₋ > 0)   ·   18 sondas exteriores rebotadas en r = 2m", 17, DUST, "mono", shadow=True)


def render_act2(base: Image.Image, glow: Image.Image, data: dict, lf: int) -> None:
    """Acto II: Tierra + cono de sombra sobre Suzaku (-42.11 deg) + frente cruzando Fermi/Swift/Wind."""
    t = lf / 155.0
    cam = np.array([-1.2 + t * 1.1, 3.2 - 0.35 * t, 11.4 - 0.6 * t])
    target = np.array([-0.8, 0.0, 0.0])
    d_b = ImageDraw.Draw(base)
    d_g = ImageDraw.Draw(glow)

    ep_sx, ep_sy, _ = project_points(np.zeros((1, 3)), cam, target, fov_deg=36.0, cy=405.0)
    ex, ey = float(ep_sx[0]), float(ep_sy[0])
    er_edge, _, _ = project_points(np.array([[0.92, 0.0, 0.0]]), cam, target, fov_deg=36.0, cy=405.0)
    er = max(36.0, abs(float(er_edge[0]) - ex))

    sh_pts = np.array([[0.0, 0.90, 0.0], [5.8, 0.68, 0.0], [5.8, -0.68, 0.0], [0.0, -0.90, 0.0]])
    ssx, ssy, _ = project_points(sh_pts, cam, target, fov_deg=36.0, cy=405.0)
    ov = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    ImageDraw.Draw(ov).polygon([(float(ssx[k]), float(ssy[k])) for k in range(4)], fill=(8, 12, 22, 165), outline=(232, 112, 104, 120))
    base.paste(Image.alpha_composite(base.convert("RGBA"), ov).convert("RGB"))
    d_b = ImageDraw.Draw(base)

    d_g.ellipse((ex - er * 1.14, ey - er * 1.14, ex + er * 1.14, ey + er * 1.14), outline=(78, 142, 198), width=2)
    d_b.ellipse((ex - er, ey - er, ex + er, ey + er), fill=(18, 36, 62), outline=(120, 192, 232), width=2)
    d_b.pieslice((ex - er, ey - er, ex + er, ey + er), start=90, end=270, fill=(44, 92, 134))

    pw = data["a2_wf"]
    t0w = max(0, lf - 10)
    wsx, wsy, _ = project_points(pw[lf], cam, target, fov_deg=36.0, cy=405.0)
    for i in range(pw.shape[1]):
        hist = pw[t0w : lf + 1, i, :]
        hsx, hsy, _ = project_points(hist, cam, target, fov_deg=36.0, cy=405.0)
        if len(hsx) > 1:
            d_g.line([(float(hsx[k]), float(hsy[k])) for k in range(len(hsx))], fill=(249, 172, 92), width=2)
        d_g.ellipse((wsx[i] - 4, wsy[i] - 4, wsx[i] + 4, wsy[i] + 4), fill=AMBER)

    draw_ring_3d(d_g, np.zeros(3), 1.95, 0.35, -0.22, cam, target, (58, 92, 118), 1, fov=36.0, cy=405.0)

    sats = data["a2_sats"][lf]
    sat_sx, sat_sy, _ = project_points(sats, cam, target, fov_deg=36.0, cy=405.0)
    # Desplazamientos manuales de etiqueta para cero colision con el disco o el frente
    specs = [
        ("Fermi/GBM", LIGHT, "visible", 26, -24),
        ("Swift/BAT", LIGHT, "visible", -132, -88),
        ("Suzaku/WAM", ROSE, "−42,11° oculto", 26, -18),
        ("Konus-Wind", AMBER, "demora +4,27 s", -10, 26),
    ]
    for i, (nm, col, tag, ox, oy) in enumerate(specs):
        px, py = float(sat_sx[i]), float(sat_sy[i])
        d_g.ellipse((px - 17, py - 17, px + 17, py + 17), outline=col, width=2)
        d_g.ellipse((px - 6.5, py - 6.5, px + 6.5, py + 6.5), fill=col)
        d_b.ellipse((px - 3.5, py - 3.5, px + 3.5, py + 3.5), fill=INK)
        draw_safe_text(d_b, px + ox, py + oy, nm, 18, col, "bold", shadow=True)
        draw_safe_text(d_b, px + ox, py + oy + 22, tag, 15, DUST, "mono", shadow=True)

    draw_safe_text(d_b, 96, 720, "127 ráfagas con elevación > 5°   ·   0/127 cortes abruptos sostenidos   ·   70/70 demoras geométricas", 17, DUST, "mono", shadow=True)


def render_act3(base: Image.Image, glow: Image.Image, data: dict, lf: int) -> None:
    """Acto III: anillos contrarrotativos (cuaterniones Physika) + curva XRT limpia."""
    t = lf / 143.0
    cam = np.array([4.4 * math.sin(t * 0.8), 2.5 - 0.3 * math.cos(t * math.pi), 8.6])
    target = np.array([1.2, 0.0, 0.0])  # Desplazar escena 3D a la izquierda para dejar XRT a la derecha
    d_b = ImageDraw.Draw(base)
    d_g = ImageDraw.Draw(glow)

    sep = 1.60 * (1.0 - sstep(min(1.0, t * 1.15)))
    r_final = 1.12 + 0.56 * sstep(min(1.0, t * 1.15))
    for cx_h, col in [(-sep, AMBER), (sep, LIGHT)] if sep > 0.08 else [(0.0, AMBER)]:
        rr = 0.80 if sep > 0.08 else r_final
        draw_ring_3d(d_g, np.array([cx_h, 0.0, 0.0]), rr, 0.38, 0.0, cam, target, col, 3, fov=36.0, cy=405.0)
        draw_ring_3d(d_g, np.array([cx_h, 0.0, 0.0]), rr * 1.28, 0.38, 0.0, cam, target, mix(col, BG, 0.45), 1, fov=36.0, cy=405.0)

    quats = data["a3_quat"][lf]
    pts = []
    cols = []
    for i in range(28):
        k = i % 14
        side = -1.0 if i < 14 else 1.0
        base_r = 1.42 if k < 7 else 2.15
        ang0 = 2.0 * math.pi * (k % 7) / 7.0
        v0 = np.array([base_r * math.cos(ang0), 0.14 * (k % 3 - 1), base_r * math.sin(ang0)])
        vr = rotate_vec_by_quat(v0, quats[i])
        vr[0] += side * sep * 0.55
        pts.append(vr)
        cols.append(AMBER if i < 14 else LIGHT)
    sx, sy, _ = project_points(np.array(pts), cam, target, fov_deg=36.0, cy=405.0)
    for i in range(28):
        d_g.ellipse((sx[i] - 7, sy[i] - 7, sx[i] + 7, sy[i] + 7), fill=cols[i])
        d_b.ellipse((sx[i] - 3, sy[i] - 3, sx[i] + 3, sy[i] + 3), fill=INK)

    # Panel derecho despejado: persistencia Swift/XRT
    gx0, gy0, gx1, gy1 = 1230, 260, 1815, 515
    d_b.line([(gx0, gy1), (gx1, gy1)], fill=BLUE, width=1)
    d_b.line([(gx0, gy0), (gx0, gy1)], fill=BLUE, width=1)
    xs = np.linspace(0.0, 1.0, 90)
    ys = np.exp(-xs * 1.45) * 0.84 + 0.11
    n_vis = max(2, int(len(xs) * ease_out(min(1.0, lf / 90.0))))
    poly = [(gx0 + xs[k] * (gx1 - gx0), gy1 - ys[k] * (gy1 - gy0)) for k in range(n_vis)]
    d_g.line(poly, fill=LIGHT, width=3)
    draw_safe_text(d_b, gx0, gy0 - 34, "Swift/XRT · persistencia > 10³ s", 19, LIGHT, "bold", shadow=True)
    draw_safe_text(d_b, gx0, gy1 + 14, "49 / 55 fuentes siguen activas en rayos X", 16, DUST, "mono", shadow=True)
    draw_safe_text(d_b, 96, 720, "339 / 339 fusiones BBH satisfacen ρ < 1 bajo espín inicial nulo (correlación χ_eff–η: ρ_s = +0,2246 < 0,25 FALLA)", 17, DUST, "mono", shadow=True)


def render_act4(base: Image.Image, glow: Image.Image, data: dict, gw_prof: np.ndarray, lf: int) -> None:
    """Acto IV: cavidad Physika (izquierda, limpia) vs perfil real GW150914-v3 (derecha)."""
    d_b = ImageDraw.Draw(base)
    d_g = ImageDraw.Draw(glow)

    # Panel izquierdo (x=96..1130, y=130..690): proyeccion centrada en cx=580
    cam = np.array([0.0, 0.0, 13.5])
    target = np.array([0.0, 0.0, 0.0])

    # Barreras verticales de la cavidad (arriba) y del horizonte GR (abajo)
    for bx, y0, y1, col in [(-2.65, 0.65, 3.22, AMBER), (2.65, 0.65, 3.22, AMBER), (0.15, -3.32, -0.70, LIGHT)]:
        bsx, bsy, _ = project_points(np.array([[bx, y0, 0.0], [bx, y1, 0.0]]), cam, target, fov_deg=36.0, cx=560.0, cy=415.0)
        d_g.line([(float(bsx[0]), float(bsy[0])), (float(bsx[1]), float(bsy[1]))], fill=col, width=4)

    p_ec = data["a4_echo"]
    t0 = max(0, lf - 12)
    esx, esy, _ = project_points(p_ec[lf], cam, target, fov_deg=36.0, cx=560.0, cy=415.0)
    for i in range(p_ec.shape[1]):
        hsx, hsy, _ = project_points(p_ec[t0 : lf + 1, i, :], cam, target, fov_deg=36.0, cx=560.0, cy=415.0)
        if len(hsx) > 1:
            d_g.line([(float(hsx[k]), float(hsy[k])) for k in range(len(hsx))], fill=ORANGE, width=2)
        d_g.ellipse((esx[i] - 5.5, esy[i] - 5.5, esx[i] + 5.5, esy[i] + 5.5), fill=AMBER)

    p_gr = data["a4_gr"]
    gsx, gsy, _ = project_points(p_gr[lf], cam, target, fov_deg=36.0, cx=560.0, cy=415.0)
    for i in range(p_gr.shape[1]):
        hsx, hsy, _ = project_points(p_gr[t0 : lf + 1, i, :], cam, target, fov_deg=36.0, cx=560.0, cy=415.0)
        if len(hsx) > 1:
            d_g.line([(float(hsx[k]), float(hsy[k])) for k in range(len(hsx))], fill=TEAL, width=2)
        d_g.ellipse((gsx[i] - 5.5, gsy[i] - 5.5, gsx[i] + 5.5, gsy[i] + 5.5), fill=LIGHT)

    draw_safe_text(d_b, 96, 88, "CAVIDAD SIMULADA (γ > 0) · 8/8 en 5B · 5/8 fuertes en 5C", 18, AMBER, "mono", shadow=True)
    draw_safe_text(d_b, 96, 436, "ABSORCIÓN PURA GR (γ = 0) · 0/16 candidatos bilaterales", 18, LIGHT, "mono", shadow=True)

    # Perfil real GW150914-v3 a la derecha (x=1205..1830, y=180..620)
    px0, py0, px1, py1 = 1205, 195, 1830, 610
    d_b.line([(px0, py1), (px1, py1)], fill=BLUE, width=1)
    d_b.line([(px0, py0), (px0, py1)], fill=BLUE, width=1)
    y_thr = py1 - (5.8 / 7.5) * (py1 - py0)
    d_b.line([(px0, y_thr), (px1, y_thr)], fill=ROSE, width=1)
    lams = gw_prof[:, 0]
    rhos = gw_prof[:, 1]
    n_vis = max(2, int(len(lams) * ease_out(min(1.0, lf / 96.0))))
    poly = [
        (
            px0 + (lams[k] - lams[0]) / max(1.0, (lams[-1] - lams[0])) * (px1 - px0),
            py1 - min(7.4, rhos[k]) / 7.5 * (py1 - py0),
        )
        for k in range(n_vis)
    ]
    d_g.line(poly, fill=LIGHT, width=3)
    draw_safe_text(d_b, px0, py0 - 34, "Perfil real GW150914-v3 (ρ_max = 3,63)", 18, LIGHT, "bold", shadow=True)
    draw_safe_text(d_b, px1, y_thr - 24, "umbral bilateral", 15, ROSE, "mono", anchor="rt", shadow=True)
    draw_safe_text(d_b, px0, py1 + 14, "60 ≤ Λ ≤ 500 (t_M)  ·  ventana ampliada 5C: 8,0 s", 15, DUST, "mono", shadow=True)

    draw_safe_text(d_b, 96, 720, "Alerta mono-detector L1 en GW190521_074359-v2 (Λ=1580, H1=0,356, L1=6,378; p_stack=0,015)", 16, DUST, "mono", shadow=True)


def render_act5(base: Image.Image, glow: Image.Image, data: dict, lf: int) -> None:
    """Acto V: 21 nodos sobre un anillo limpio de radio 2.15 m rodeando el sello central."""
    t = lf / 131.0
    ang = 0.25 + t * 0.72
    cam = np.array([2.2 * math.sin(ang), 1.45, 7.6])
    target = np.array([0.0, 0.0, 0.0])
    d_b = ImageDraw.Draw(base)
    d_g = ImageDraw.Draw(glow)

    # Usar posiciones de Physika pero normalizar suavemente al radio minimo 2.05 en el ultimo tramo
    # para que los 21 nodos dibujen una corona limpia alrededor del texto central.
    raw = data["a5_nodes"][lf]
    radii = np.linalg.norm(raw, axis=1, keepdims=True)
    lock = sstep((t - 0.18) / 0.58)
    angs = np.linspace(0.0, 2.0 * math.pi, 21, endpoint=False) + t * 0.45
    ring_ideal = np.column_stack([2.15 * np.cos(angs), 1.15 * np.sin(angs), 0.75 * np.sin(angs)])
    pts = raw * (1.0 - lock) + ring_ideal * lock

    nsx, nsy, _ = project_points(pts, cam, target, fov_deg=36.0, cy=405.0)
    poly = [(float(nsx[i]), float(nsy[i])) for i in range(21)] + [(float(nsx[0]), float(nsy[0]))]
    d_g.line(poly, fill=(76, 152, 154), width=2)
    draw_ring_3d(d_g, np.zeros(3), 2.15, 0.52, 0.0, cam, target, (105, 195, 186), 1, fov=36.0, cy=405.0)

    for i in range(21):
        col = LIGHT if i < 12 else AMBER
        d_g.ellipse((nsx[i] - 9, nsy[i] - 9, nsx[i] + 9, nsy[i] + 9), fill=col)
        d_b.ellipse((nsx[i] - 4, nsy[i] - 4, nsx[i] + 4, nsy[i] + 4), fill=INK)

    cx0, cy0, _ = project_points(np.zeros((1, 3)), cam, target, fov_deg=36.0, cy=405.0)
    cx, cy = float(cx0[0]), float(cy0[0])
    draw_safe_text(d_b, cx, cy - 32, "21 / 21 SUITES", 36, INK, "title", anchor="mm", shadow=True)
    draw_safe_text(d_b, cx, cy + 12, "0 agujeros blancos confirmados", 21, AMBER, "strong", anchor="mm", shadow=True)
    draw_safe_text(d_b, cx, cy + 44, "GitHub  ·  Zenodo  ·  Lean 4", 17, LIGHT, "mono", anchor="mm", shadow=True)

    draw_safe_text(d_b, 96, 720, "Independent replication, critical review and counterexamples are welcome.", 17, DUST, "mono", shadow=True)


def write_srt() -> None:
    blocks = [
        ("00:00:00,000", "00:00:06,000", "¿Qué huellas observables dejaría un agujero blanco? En Vaidya saliente, la luz escapa y ningún aviso exterior entra."),
        ("00:00:06,000", "00:00:12,500", "127 ráfagas gamma visibles con python-atFunctions. Ningún corte abrupto sostenido; 70/70 demoras siguen el vuelo de la luz."),
        ("00:00:12,500", "00:00:18,500", "49/55 fuentes persisten en Swift/XRT (>10³ s). 339/339 fusiones GWTC cumplen ρ < 1 bajo espín inicial nulo."),
        ("00:00:18,500", "00:00:24,500", "16 fusiones reales hasta 8,0 s: ningún eco bilateral. Inyecciones: 8/8 en 5B y 5/8 fuertes en 5C."),
        ("00:00:24,500", "00:00:30,000", "42 hipótesis (24 cumplen, 12 fallan, 4 indet., 2 corregidas). 168 declaraciones en Lean 4. Resultado abierto."),
    ]
    lines = []
    for i, (a, b, txt) in enumerate(blocks, 1):
        lines.extend([str(i), f"{a} --> {b}", txt, ""])
    SRT_PATH.parent.mkdir(parents=True, exist_ok=True)
    SRT_PATH.write_text("\n".join(lines), encoding="utf-8")


def main() -> None:
    MP4_PATH.parent.mkdir(parents=True, exist_ok=True)
    CONTACT_PATH.parent.mkdir(parents=True, exist_ok=True)

    npz = np.load(NPZ_PATH, allow_pickle=False)
    data = {k: npz[k] for k in npz.files}
    gw_json = json.loads(PILOT_GW_PATH.read_text("utf-8"))
    gw_prof = np.array(gw_json["profile_real"], dtype=np.float64)

    bg_static, stars = make_background()
    write_srt()

    meta_txt = OUT_DIR / "video/chapters.ffmeta"
    ch = [
        ";FFMETADATA1",
        "title=VIDA Pathfinder & Quantum — Observational Null Bounds & Lean 4",
        "artist=Miguel Elias Flores (Independent researcher, Mexico)",
        "comment=Companion 30s silent film v2. Physika 0.2.0 rigid-body kinematics used strictly as illustrative mechanical analogy.",
    ]
    for s, e, title in ACTS:
        ch += [
            "[CHAPTER]",
            "TIMEBASE=1/1000",
            f"START={int(round(s * 1000 / FPS))}",
            f"END={int(round(e * 1000 / FPS))}",
            f"title={title}",
        ]
    meta_txt.write_text("\n".join(ch) + "\n", encoding="utf-8")

    tmp_mp4 = MP4_PATH.with_suffix(".tmp.mp4")
    cmd = [
        "ffmpeg", "-hide_banner", "-loglevel", "error", "-y",
        "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", f"{W}x{H}", "-framerate", str(FPS),
        "-i", "pipe:0",
        "-i", str(meta_txt),
        "-map", "0:v:0", "-map_metadata", "1", "-map_chapters", "1", "-an",
        "-vf", "scale=in_range=full:out_range=tv:out_color_matrix=bt709,format=yuv420p",
        "-colorspace", "bt709", "-color_primaries", "bt709", "-color_trc", "bt709",
        "-c:v", "libx264", "-threads", "2", "-preset", "medium", "-crf", "16",
        "-g", "48", "-keyint_min", "24", "-movflags", "+faststart",
        str(tmp_mp4),
    ]
    flags = getattr(subprocess, "CREATE_NO_WINDOW", 0) | getattr(subprocess, "IDLE_PRIORITY_CLASS", 0)
    proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, creationflags=flags)

    sample_idx = {24, 118, 172, 268, 326, 412, 472, 558, 616, 694}
    samples: list[Image.Image] = []

    try:
        for gf in range(TOTAL_FRAMES):
            act_idx = 0
            for idx, (s, e, _) in enumerate(ACTS):
                if s <= gf < e:
                    act_idx = idx
                    lf = gf - s
                    act_len = e - s
                    break

            base = bg_static.copy()
            glow = Image.new("RGB", (W, H), (0, 0, 0))
            draw_stars(ImageDraw.Draw(base), stars, gf / FPS)

            if act_idx == 0:
                render_act1(base, glow, data, lf)
            elif act_idx == 1:
                render_act2(base, glow, data, lf)
            elif act_idx == 2:
                render_act3(base, glow, data, lf)
            elif act_idx == 3:
                render_act4(base, glow, data, gw_prof, lf)
            else:
                render_act5(base, glow, data, lf)

            frame = apply_bloom(base, glow, strength=0.86)
            draw_hud_overlay(frame, act_idx, lf, act_len, gf)

            fade = 1.0
            if lf < 10:
                fade = sstep((lf + 1) / 10.0)
            elif lf >= act_len - 10:
                fade = sstep((act_len - lf) / 10.0)
            if fade < 0.999:
                frame = Image.blend(Image.new("RGB", (W, H), BG), frame, fade)

            if gf in sample_idx:
                samples.append(frame.resize((640, 360), Image.Resampling.LANCZOS))
            proc.stdin.write(frame.tobytes())
            if (gf + 1) % 144 == 0:
                print(f"Renderizado v2 {gf + 1}/{TOTAL_FRAMES} cuadros", flush=True)
    finally:
        if proc.stdin:
            proc.stdin.close()
        err = proc.stderr.read().decode("utf-8", errors="replace") if proc.stderr else ""
        rc = proc.wait()

    if rc != 0:
        raise RuntimeError(f"FFmpeg error ({rc}): {err[-500:]}")
    os.replace(tmp_mp4, MP4_PATH)
    meta_txt.unlink(missing_ok=True)

    sheet = Image.new("RGB", (1280, 1800), BG)
    for k, tile in enumerate(samples):
        r, c = divmod(k, 2)
        sheet.paste(tile, (c * 640, r * 360))
    sheet.save(CONTACT_PATH, optimize=True)

    sha_mp4 = hashlib.sha256(MP4_PATH.read_bytes()).hexdigest()
    info = {
        "version": "v3",
        "mp4": MP4_PATH.name,
        "bytes": MP4_PATH.stat().st_size,
        "sha256": sha_mp4,
        "width": W,
        "height": H,
        "fps": FPS,
        "frames": TOTAL_FRAMES,
        "duration_s": TOTAL_FRAMES / FPS,
        "contact_sheet": CONTACT_PATH.name,
    }
    META_RENDER_PATH.write_text(json.dumps(info, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(info, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
