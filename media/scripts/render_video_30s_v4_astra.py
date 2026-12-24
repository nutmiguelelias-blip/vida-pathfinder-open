"""V.I.D.A. Pathfinder · edición v4, 720 cuadros RGB, 24 fps, 30,000 s.

--preview-only compone diez muestras directamente, sin preparar la exportación.
Physika 0.2.0 (Jolt 5.7.0) aporta cinemática de cuerpos rígidos. Es una
analogía mecánica ilustrativa. No resuelve las ecuaciones de Einstein,
las métricas de Vaidya o Schwarzschild ni la mecánica cuántica.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import subprocess
from functools import lru_cache
from pathlib import Path
from time import perf_counter

import numpy as np
from PIL import Image, ImageChops, ImageDraw, ImageFilter, ImageFont

W, H, STAGE = 1920, 1080, 780
FPS, TOTAL_FRAMES, HOLD = 24, 720, 684
KEY_FRAMES = (24, 118, 172, 268, 326, 412, 472, 558, 616, 694)
SCRIPT_DIR = Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent


def source_path(name: str, *folders: Path) -> Path:
    """La copia junto al guion siempre tiene preferencia."""
    paths = [folder / name for folder in (SCRIPT_DIR, *folders)]
    return next((p for p in paths if p.is_file()), paths[-1])


NPZ_PATH = source_path("trayectorias_physika_30s.npz", ROOT, ROOT / "resultados")
PILOT_GW_PATH = source_path(
    "CALIBRACION_PILOTO_GW150914.json", ROOT, ROOT / "resultados",
    ROOT.parent / "VIDA-Pathfinder-ecos-gw-01" / "resultados",
)
LOCAL = NPZ_PATH.parent == SCRIPT_DIR or PILOT_GW_PATH.parent == SCRIPT_DIR
OUT_DIR = SCRIPT_DIR if LOCAL else ROOT
VIDEO_DIR = OUT_DIR if LOCAL else ROOT / "video"
MP4_PATH = VIDEO_DIR / "VIDA-Pathfinder-Quantum-30s.mp4"
SRT_PATH = MP4_PATH.with_suffix(".srt")
CONTACT_PATH = (SCRIPT_DIR / "hoja_contacto_video_30s_v4.png" if LOCAL else
                ROOT / "figuras" / "hoja_contacto_video_30s.png")
META_RENDER_PATH = (SCRIPT_DIR if LOCAL else ROOT / "resultados") / "video_render_meta.json"
PREVIEW_PATH = SCRIPT_DIR / "hoja_contacto_v4_preview.png"

BG, BAND, CARD = (3, 7, 15), (6, 11, 20), (11, 20, 32)
INK, DUST, SOFT = (255, 247, 228), (196, 213, 225), (145, 174, 195)
LIGHT, TEAL, ICE = (132, 251, 228), (47, 176, 178), (170, 220, 255)
AMBER, PEACH, ROSE = (255, 184, 90), (255, 221, 169), (255, 139, 128)
BLUE, FAINT = (59, 92, 117), (33, 54, 73)
TAU = math.tau
ACTS = (
    (0, 144, "VIDA QUANTUM"),
    (144, 300, "CORTE TRIPLE  ·  atFunctions"),
    (300, 444, "GWTC  /  Swift/XRT"),
    (444, 588, "ECOS POST-HORIZONTE"),
    (588, 720, "PROTOCOLO DESTINO"),
)

# Los saltos de línea cambian el encuadre, nunca los identificadores de Lean.
# CorteTriple.lean se cita hasta el primer conjuntivo, tal como en FACTS.
ACT_COPY = (
    dict(
        title=("¿Qué huella dejaría", "un agujero blanco?"),
        sub=("En el modelo de Vaidya saliente, una señal exterior",
             "no alcanza la región blanca bajo estas hipótesis."),
        status="La maqueta no simula relatividad general ni mecánica cuántica.",
        tag="Physika 0.2.0  ·  Jolt 5.7.0    /    Analogía mecánica ilustrativa",
        lean_file="VidaQuantumCompleta.lean",
        lean_lines=(
            "theorem clic_exterior_no_llega {r m : ℝ → ℝ} {a b : ℝ}",
            "    (detector : 2*m a ≤ r a) (hr : 0 < r b)",
            "    (blanca : 0 < Blanca.exterior (r b) ∧ 0 < Blanca.interiorLuz (m b) (r b)) :",
            "    ¬ Blanca.tramo r m a b",
        ),
    ),
    dict(
        title=("127 ráfagas visibles.", "0 cortes abruptos sostenidos."),
        sub=("La muestra reúne ráfagas con elevación > 5°.",
             "70/70 controles favorecen la demora geométrica."),
        status="ISAS/JAXA  ·  python-atFunctions  ·  Geometría de observación",
        tag="Frente plano    /    Posiciones y tiempos ilustrativos",
        lean_file="CorteTriple.lean",
        lean_lines=(
            "theorem cancela_emision_triple (e bA bB bC ηA ηB ηC : ℝ) :",
            "    (llegada e bA ηA - llegada e bB ηB = (bB - bA) + (ηA - ηB)) ∧ ...",
        ),
    ),
    dict(
        title=("Dos poblaciones", "independientes."),
        sub=("En las fusiones se contrastó la cota de masa.",
             "En las ráfagas se buscó la estela en rayos X."),
        status="GWTC (LVK/GWOSC)      /      Swift/XRT (UKSSDC)",
        tag="Physika 0.2.0    /    28 rotores como analogía mecánica",
        lean_file="Nivel45Blanco.lean",
        lean_lines=(
            "theorem supervivencia_xrt_niega_cese_bolometrico (G X : ℝ)",
            "    (hG : G = 0) (hX : 0 < X) :",
            "    0 < G + X ∧ G + X ≠ 0",
        ),
    ),
    dict(
        title=("16 fusiones estudiadas.", "0 candidatos bilaterales."),
        sub=("10/16 medibles entre 5B y 5C. Con eco inyectado,",
             "se recuperaron 8/8 en 5B y 5/8 fuertes en 5C."),
        status="5C  ·  Alerta solo en L1 (GW190521_074359-v2)   /   Pila suavizada  p_stack = 0,015",
        tag="Maqueta mecánica Physika    /    Piloto de calibración en datos de GWOSC",
        lean_file="EcosHorizonte.lean",
        lean_lines=(
            "theorem absorcion_pura_sin_ecos (K : ℕ) (γ : ℝ) (hγ : γ = 0) :",
            "    (∀ k : ℕ, 1 ≤ k → γ ^ k = 0) ∧",
            "    ∑ k ∈ Finset.range (K + 1), (γ ^ 2) ^ k = 1",
        ),
    ),
    dict(
        title=("42 hipótesis a prueba.", "El resultado sigue abierto."),
        sub=("24 cumplen · 12 fallan · 4 indet. · 2 rev./corr.",
             "Lean 4 verificó 168 declaraciones y 3 ejemplos."),
        status="Miguel Elías Flores  ·  Investigador independiente  ·  México",
        tag="Ciencia abierta    /    202 entradas  ·  19 archivos Lean",
        lean_file="StackingEcos.lean",
        lean_lines=(
            "theorem no_identificabilidad_global_por_pila_nula",
            "    {α β : Type*} (t₁ t₂ : α) (obs : α → β) (P : α → Prop)",
            "    (hobs : obs t₁ = obs t₂) (hP₁ : P t₁) (hP₂ : ¬ P t₂) :",
            "    ¬ ∃ dec : β → Bool, ∀ t : α, dec (obs t) = true ↔ P t",
        ),
    ),
)


def sstep(t):
    t = min(1.0, max(0.0, t))
    return t * t * (3 - 2 * t)


def dim(color, f):
    f = max(0.0, min(1.0, f))
    return tuple(round(c * f) for c in color)


def mix(a, b, t):
    return tuple(round(x + (y - x) * t) for x, y in zip(a, b))


def decimal(value, places=2):
    return f"{value:.{places}f}".replace(".", ",")


def read_inputs():
    """Calcula eventos una sola vez, sin mutar ni volver a guardar el NPZ."""
    with np.load(NPZ_PATH, allow_pickle=False) as src:
        d = {k: src[k].astype(np.float64) for k in src.files}
    shapes = {"a1_in": (144, 18, 3), "a1_out": (144, 32, 3),
              "a2_wf": (156, 16, 3), "a2_sats": (156, 4, 3),
              "a3_quat": (144, 28, 4), "a4_echo": (144, 8, 3),
              "a4_gr": (144, 8, 3), "a5_nodes": (132, 21, 3)}
    for name, shape in shapes.items():
        if d[name].shape != shape or not np.isfinite(d[name]).all():
            raise ValueError(f"Trayectoria inválida en {name}, se esperaba {shape}")

    incoming = d["a1_in"]
    radii = np.linalg.norm(incoming, axis=2)
    when = radii.argmin(axis=0)
    if np.any((when == 0) | (when == len(incoming) - 1)):
        raise ValueError("Falta un mínimo radial interior de las sondas")
    d["impact_frame"] = when
    d["impact_xyz"] = incoming[when, np.arange(len(when))]

    # La envolvente del frente libre sigue en +x. Los cuerpos que chocan
    # contra la Tierra en Jolt se desvían, pero ya no emiten luz en la toma.
    wf = d["a2_wf"]
    radius = d["a2_earth_r"][0]
    offset2 = (wf[0, :, 1:] ** 2).sum(axis=1)
    free = offset2 > radius**2
    x_wavefront = np.median(wf[:, free, 0], axis=1)
    if not np.all(np.diff(x_wavefront) > 0):
        raise ValueError("El frente libre no avanza en +x")
    d["x_wavefront"] = x_wavefront
    entry = -np.sqrt(np.maximum(0, radius**2 - offset2))
    # Cortar en el primer contacto, incluida la superficie finita de la sonda.
    diverted = np.linalg.norm(wf[:, :, 1:] - wf[0, :, 1:], axis=2) > 1e-5
    blocked = (~free) & ((x_wavefront[:, None] >= entry) | diverted)
    d["blocked"] = np.logical_or.accumulate(blocked, axis=0)
    d["arrivals"] = {}
    for i in (3, 1, 0):  # Konus-Wind, Swift/BAT, Fermi/GBM. Suzaku está oculto.
        delta = x_wavefront - d["a2_sats"][:, i, 0]
        hits = np.flatnonzero((delta[1:] >= 0) & (delta[:-1] < 0)) + 1
        if len(hits) != 1:
            raise ValueError(f"Cruce ambiguo del frente con el satélite {i}")
        d["arrivals"][i] = int(hits[0])

    # Los centros de los cuerpos tienen radio finito. La inversión de la
    # velocidad marca el contacto, no la igualdad del centro con ±2,65.
    dx = np.diff(d["a4_echo"][:, :, 0], axis=0)
    d["echo_frames"] = [np.flatnonzero(a[1:] * a[:-1] < 0) + 1 for a in dx.T]
    pilot = json.loads(PILOT_GW_PATH.read_text(encoding="utf-8-sig"))
    prof = np.asarray(pilot["profile_real"], dtype=float)
    real = pilot["real"]
    peak = prof[prof[:, 1].argmax()]
    if (pilot["evento"] != "GW150914-v3" or pilot["protocolo"] != "v2"
            or not np.allclose(peak, (real["lambda_best"], real["rho_net_max"]))
            or not np.all(np.diff(prof[:, 0]) > 0)
            or real["clase"] != "RINGDOWN_GR_SIN_ECO"):
        raise ValueError("Perfil o máximo del piloto 5B incoherente")
    injections = [(a["resultado"]["lambda_best"], a["lambda_true"],
                   a["resultado"]["rho_net_max"]) for a in pilot["calibraciones_eco"]]
    if (len(injections) != 2 or not np.allclose(peak, (164, 3.63), atol=.005)
            or not np.allclose(injections, [(148, 160, 7.37), (240, 240, 9.38)], atol=.005)
            or np.min(prof[:, 1]) < 0 or np.max(prof[:, 1]) > 10.5):
        raise ValueError("Revisar la calibración y los límites del gráfico")
    d.update(profile=prof, peak=peak, injections=injections, event=pilot["evento"])
    return d


# Tipografía en píxeles enteros. Una misma línea de base para ambos tipos de letra.
@lru_cache(128)
def font(size, face="normal"):
    # Cambria (TTC, índice 0) usa cifras alineadas (0 de altura de mayúscula),
    # evitando confundir "0 cortes..." / "0 candidatos..." con la letra "o".
    names = dict(title="cambria.ttc", normal="segoeui.ttf", strong="seguisb.ttf",
                 mono="consola.ttf", bold="consolab.ttf", sym="seguisym.ttf")
    path = Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts" / names[face]
    return ImageFont.truetype(str(path), size, index=0)


@lru_cache(None)
def supports(face, ch):
    """Compara la máscara con el glifo ausente de la fuente instalada."""
    if ch.isascii():
        return True
    f = font(36, face)
    mark = f.getmask(ch)
    empty = f.getmask("\uffff")
    return bool(mark.getbbox()) and (mark.size != empty.size or bytes(mark) != bytes(empty))


def guard(draw, box, text, limits):
    x0, y0, x1, y1 = box
    l, t, r, b = limits
    if x0 < l or y0 < t or x1 > r or y1 > b:
        raise ValueError(f"Texto fuera de zona {limits} en {box} para {text!r}")
    if not hasattr(draw, "text_boxes"):
        draw.text_boxes = []
    for (a, b, c, d), other in draw.text_boxes:
        if x0 < c and x1 > a and y0 < d and y1 > b:
            raise ValueError(f"Se superponen {text!r} y {other!r}")
    draw.text_boxes.append((box, text))


def draw_safe_text(draw, x, y, text, size, color, face="normal", anchor="lt",
                   maxw=None, limits=(48, 19, W - 48, STAGE - 18), shadow=False):
    """Mide la tinta antes de pintar. Nunca corta palabras ni silencia errores."""
    xy = (round(x), round(y))
    if not all(supports(face, ch) for ch in text):
        raise ValueError(f"Falta un símbolo de {face} en {text!r}")
    while True:
        f = font(size, face)
        box = draw.textbbox(xy, text, font=f, anchor=anchor)
        if maxw is None or box[2] - box[0] <= maxw:
            break
        size -= 1
        if size < 16:
            raise ValueError(f"Ancho insuficiente para {text!r}")
    guard(draw, box, text, limits)
    if shadow:
        draw.text((xy[0] + 1, xy[1] + 2), text, font=f, fill=BG, anchor=anchor)
    draw.text(xy, text, font=f, fill=color, anchor=anchor)
    return box


def lean_runs(line):
    """Conserva todos los caracteres, incluidos los espacios de indentación."""
    for token in re.findall(r"[\w.]+|\s+|.", line):
        color = INK
        if token == "theorem" or token in ("¬", "∧", "∀", "∃", "↔", "≤", "≠", "∈", "→"):
            color = LIGHT
        elif token.startswith(("Blanca.", "Finset.")) or token in ("ℝ", "ℕ", "Bool", "∑"):
            color = AMBER
        elif token in "(),{}:":
            color = SOFT
        face, buf = "", ""
        for ch in token:
            use = "sym" if ch in "ℝℕ∑∈∀∃↔∧≤≠¬→₁₂" or not supports("mono", ch) else "mono"
            if not supports(use, ch):
                raise ValueError(f"Glifo Lean ausente U+{ord(ch):04X}")
            if buf and use != face:
                yield buf, face, color
                buf = ""
            buf += ch
            face = use
        if buf:
            yield buf, face, color


def lean_line(draw, line, baseline):
    runs = tuple(lean_runs(line))
    size = 24
    while sum(font(size, face).getlength(s) for s, face, _ in runs) > 997:
        size -= 1
        if size < 19:
            raise ValueError(f"Línea Lean demasiado ancha {line!r}")
    x = 807.0
    cuts, boxes = [round(x)], []
    for s, face, color in runs:
        f = font(size, face)
        if not s.isspace():
            pos = (round(x), baseline)
            boxes.append(draw.textbbox(pos, s, font=f, anchor="ls"))
            draw.text(pos, s, font=f, fill=color, anchor="ls")
        cuts.extend(round(x + f.getlength(s[:i])) for i in range(1, len(s) + 1))
        x += f.getlength(s)
    box = (min(a for a, _, _, _ in boxes), min(b for _, b, _, _ in boxes),
           max(c for _, _, c, _ in boxes), max(d for _, _, _, d in boxes))
    guard(draw, box, line, (800, 63, 1828, 234))
    return cuts, box


@lru_cache(5)
def band_assets(index):
    """Precompone la banda de 300 px una vez por acto. El cursor revela su texto."""
    info = ACT_COPY[index]
    band = Image.new("RGB", (W, H - STAGE), BAND)
    b = ImageDraw.Draw(band)
    b.rectangle((775, 19, 1850, 277), fill=CARD)
    b.line((775, 19, 775, 277), fill=TEAL, width=3)
    b.line((805, 57, 1822, 57), fill=FAINT)
    b.line((805, 235, 1822, 235), fill=FAINT)
    left = (64, 18, 752, 279)
    for n, line in enumerate(info["title"]):
        draw_safe_text(b, 71, 31 + n * 51, line, 45, INK, "title", maxw=674, limits=left)
    for n, line in enumerate(info["sub"]):
        draw_safe_text(b, 73, 149 + n * 35, line, 25, DUST, maxw=671, limits=left)
    draw_safe_text(b, 73, 249, info["status"], 19, PEACH, "normal", maxw=672, limits=left)
    right = (798, 22, 1830, 274)
    label = "LEAN 4   /   " + ("EXTRACTO · PRIMER CONJUNTIVO" if index == 1 else "TEOREMA CONDICIONAL")
    draw_safe_text(b, 807, 32, label, 18, LIGHT, "bold", limits=right)
    draw_safe_text(b, 1821, 32, info["lean_file"], 18, DUST, "mono", "rt", limits=right)
    draw_safe_text(b, 807, 248, "v4.37.0-rc1   ·   #print axioms", 18, SOFT, "mono", limits=right)
    draw_safe_text(b, 1821, 248, "0 sorryAx", 18, LIGHT, "bold", "rt", limits=right)
    lines = info["lean_lines"]
    baseline = 153 - (len(lines) - 1) * 18
    rows = [lean_line(b, line, baseline + k * 36) for k, line in enumerate(lines)]
    return band, rows, sum(map(len, lines))


def compose_band(frame, index, lf, act_len):
    band, rows, length = band_assets(index)
    frame.paste(band, (0, STAGE))
    draw = ImageDraw.Draw(frame)
    start = ACTS[index][0]
    for n, (a, b, _) in enumerate(ACTS):
        left = 72 + round(a * 1776 / TOTAL_FRAMES)
        right = 72 + round(b * 1776 / TOTAL_FRAMES) - 5
        draw.line((left, STAGE, right, STAGE), fill=BLUE, width=2)
        frac = 1.0 if n < index else (lf + 1) / act_len if n == index else 0
        if index == 4 and n == 4:
            frac = min(1.0, (lf + 1) / (HOLD - start))
        if frac:
            draw.line((left, STAGE, left + round((right - left) * frac), STAGE),
                      fill=LIGHT if n == index else TEAL, width=2)
    visible = round(length * min(1, max(0, (lf - 2) / (act_len * .48))))
    cursor = None
    for cuts, (x0, y0, x1, y1) in rows:
        count = len(cuts) - 1
        if visible < count:
            x = cuts[max(0, visible)]
            draw.rectangle((x, STAGE + y0 - 1, 1829, STAGE + y1 + 1), fill=CARD)
            if cursor is None:
                cursor = (x + 2, STAGE + y0)
        visible -= count
    if cursor is not None and lf % 10 < 7:
        x, y = cursor
        draw.rectangle((x, y, x + 3, y + 21), fill=LIGHT)



# Capas de luz. Los campos de color se calculan con matrices, sin recorrer píxeles.
def rgb(values):
    return Image.fromarray(np.clip(values, 0, 255).astype(np.uint8))


def field(w, h):
    return np.arange(w, dtype=np.float32)[None, :], np.arange(h, dtype=np.float32)[:, None]


def add_tint(arr, mask, col):
    for i, value in enumerate(col):
        arr[:, :, i] += mask * value


def screen_at(dst, src, x, y):
    """Mezcla luz sólo donde se cruzan el destello y el lienzo."""
    left, top = round(x - src.width / 2), round(y - src.height / 2)
    box = (left, top, left + src.width, top + src.height)
    dst.paste(ImageChops.screen(dst.crop(box), src), (left, top))


def ellipse(x, y, rx, ry=None):
    ry = rx if ry is None else ry
    return (x - rx, y - ry, x + rx, y + ry)


def points(xs, ys):
    return list(zip(xs.tolist(), ys.tolist()))


def noise_map(w, h, seed, scales):
    rng = np.random.default_rng(seed)
    result = np.zeros((h, w), dtype=np.float32)
    for s, amt in scales:
        noise = rng.standard_normal((max(2, h // s), max(2, w // s)), dtype=np.float32)
        grid = Image.fromarray(noise).resize((w, h), Image.Resampling.BICUBIC)
        result += np.asarray(grid) * amt
    return result


@lru_cache(1)
def make_background():
    """Polvo estelar fijo, con una franja de nebulosa diagonal de bajo contraste."""
    w, h = W // 2, STAGE // 2
    xx, yy = field(w, h)
    x, y = (xx - w * .5) / w, (yy - h * .5) / h
    gas = noise_map(w, h, 614, ((86, .6), (42, .32), (17, .23), (7, .13), (3, .08)))
    ridge = np.exp(-((y + .40 * x + .06 * np.sin(9 * x) + .065 * gas) / .15) ** 2)
    dust = ridge * np.maximum(.08, .68 + gas) * .46
    dark = np.exp(-6.6 * x * x - 5 * y * y)
    sky = np.zeros((h, w, 3), dtype=np.float32) + np.float32(BG)
    add_tint(sky, dark, (7, 17, 31))
    add_tint(sky, (dust + .2) * np.exp(-10 * (x - .19)**2), (8, 29, 44))
    add_tint(sky, (dust + .12) * np.exp(-16 * (x + .25)**2), (47, 22, 20))
    sky *= (1 - .56 * (2 * y)**4)[:, :, None]
    image = rgb(sky).resize((W, STAGE), Image.Resampling.BICUBIC)
    pen = ImageDraw.Draw(image)
    rng = np.random.default_rng(20261224)
    for i in range(2200):
        x0, y0 = rng.uniform(0, W), rng.uniform(0, STAGE)
        if i < 940:
            y0 = 390 - .19 * (x0 - W / 2) + rng.normal(0, 103)
        if y0 < 70 or y0 > STAGE - 55:
            continue
        c = (ICE, INK, PEACH, LIGHT)[i % 4]
        val = float(rng.random()**4)
        if i % 71 == 0:
            pen.line((x0 - 3, y0, x0 + 3, y0), fill=dim(c, .22))
            pen.line((x0, y0 - 3, x0, y0 + 3), fill=dim(c, .22))
            pen.ellipse(ellipse(x0, y0, 1), fill=dim(c, .72))
        else:
            pen.point((x0, y0), fill=dim(c, .14 + .61 * val))
    return image


@lru_cache(48)
def flare(color, r):
    x, y = field(2 * r + 1, 2 * r + 1)
    q = ((x - r)**2 + (y - r)**2) / (r*r)
    power = .70 * np.exp(-q * 30) + .30 * np.exp(-q * 4.8)
    return rgb(power[:, :, None] * np.float32(color))


def bead(scene, x, y, color, r=5, power=1.0, halo=24):
    if power <= .015:
        return
    if power >= .9:
        screen_at(scene.light, flare(dim(color, .59), halo), x, y)
    scene.g.ellipse(ellipse(x, y, r), fill=dim(color, power))
    if r >= 3:
        scene.g.ellipse(ellipse(x, y, r * .46), fill=dim(INK, power))


def trail(pen, path, col, width=4, power=1):
    """La cola pierde brillo y ancho a medida que se aleja de la cabeza."""
    for j in range(1, len(path)):
        f = j / (len(path) - 1)
        pen.line((tuple(path[j - 1]), tuple(path[j])), fill=dim(col, power * f**1.55),
                 width=max(1, round(width * f)))


def dashed(pen, x0, y0, x1, y1, color, step=15, width=1):
    n = max(1, round(math.hypot(x1 - x0, y1 - y0) / step))
    for j in range(n):
        a, b = j / n, (j + .54) / n
        pen.line((x0 + a*(x1-x0), y0 + a*(y1-y0), x0 + b*(x1-x0), y0 + b*(y1-y0)),
                 fill=color, width=width)


def bloom(base, light):
    small = light.resize((W // 4, STAGE // 4), Image.Resampling.BILINEAR)
    haze = Image.blend(small.filter(ImageFilter.GaussianBlur(2.1)),
                       small.filter(ImageFilter.GaussianBlur(8.5)), .48)
    core = ImageChops.screen(base, light)
    return ImageChops.screen(core, haze.resize(base.size, Image.Resampling.BILINEAR))


class LightPen:
    """Trazos a doble resolución. La luz de una estela tenue no borra el núcleo."""
    def __init__(self):
        self.image = Image.new("RGB", (2*W, 2*STAGE))
        self.draw = ImageDraw.Draw(self.image)

    def line(self, path, fill, width=1, joint=None):
        if isinstance(path[0], (tuple, list)):
            path = [(round(x*2), round(y*2)) for x, y in path]
        else:
            path = tuple(round(v*2) for v in path)
        self.draw.line(path, fill=fill, width=width*2, joint=joint)

    def ellipse(self, box, fill=None, outline=None, width=1):
        self.draw.ellipse(tuple(round(v*2) for v in box), fill, outline, width*2)

    def polygon(self, path, fill):
        self.draw.polygon([(round(x*2), round(y*2)) for x, y in path], fill=fill)


class Scene:
    """Los rótulos se colocan al final, fuera de la difusión luminosa."""
    def __init__(self):
        self.base = make_background().copy()
        self.light = Image.new("RGB", (W, STAGE))
        self.b, self.g = ImageDraw.Draw(self.base), LightPen()
        self.labels = []

    def text(self, *args, **opts):
        self.labels.append((args, opts))

    def finish(self, index, lf):
        s, e, name = ACTS[index]
        # Cortes breves entre escenas. Ninguna atenuación al salir de la portada.
        light = ImageChops.screen(self.light, self.g.image.reduce(2))
        upper = bloom(self.base, light)
        fade = min(.45 + .55 * sstep(lf / 7), 1 if index == 4 else .45 + .55 * sstep((e-s-1-lf) / 6))
        if fade < 1:
            upper = Image.blend(Image.new("RGB", upper.size, BG), upper, fade)
        draw = ImageDraw.Draw(upper)
        draw_safe_text(draw, 72, 34, f"{index+1:02d}", 21, AMBER, "bold")
        draw.line((112, 42, 154, 42), fill=TEAL, width=2)
        draw_safe_text(draw, 174, 33, name, 21, LIGHT, "bold")
        draw_safe_text(draw, 1848, 31, ACT_COPY[index]["tag"], 21, DUST, "normal", "rt", maxw=1050)
        for args, opts in self.labels:
            draw_safe_text(draw, *args, **opts)
        frame = Image.new("RGB", (W, H), BAND)
        frame.paste(upper, (0, 0))
        compose_band(frame, index, lf, e - s)
        return frame


# I ─────────────────────────────────────────────────────────────────────────
@lru_cache(1)
def shell_texture():
    """Cáscara de Fresnel. El limbo devuelve más luz que el centro transparente."""
    n, r = 600, 256
    xx, yy = field(n, n)
    x, y = (xx - n/2) / r, (yy - n/2) / r
    u = np.hypot(x, y)
    z = np.sqrt(np.maximum(0, 1 - u*u))
    phi = np.arctan2(y, x)
    edge = (1 - z)**3.3 * (u <= 1)
    spec = (.5 + .5 * np.cos(phi + 2.35))**7 + .65 * (.5 + .5 * np.cos(phi - .8))**10
    filaments = np.sin(29 * u + 4 * np.sin(phi * 3) + 5 * np.sin(6 * phi + 8*u))
    im = np.zeros((n, n, 3), dtype=np.float32)
    add_tint(im, (u <= 1) * (.4 + .6*u + .1*filaments), (3, 25, 36))
    add_tint(im, edge * (.49 + spec), (86, 220, 250))
    add_tint(im, np.exp(-abs(u - 1) * 28) * (.2 + spec), (16, 78, 101))
    add_tint(im, np.exp(-((u - .998) / .005)**2) * (.55 + spec), (170, 240, 250))
    add_tint(im, np.exp(-((u - .961) / .009)**2) * spec, (60, 114, 144))
    add_tint(im, np.exp(-((u - 1.018) / .0028)**2) * spec, (218, 139, 64))
    return rgb(im)


@lru_cache(1)
def nucleus():
    """Luz integrada en profundidad y filamentos de plasma de la ilustración."""
    n = 544
    xx, yy = field(n, n)
    x, y = (xx - n/2) / 91, (yy - n/2) / 91
    r, a = np.hypot(x, y), np.arctan2(y, x)
    mist = noise_map(n, n, 304, ((26, .19), (9, .12), (3, .06)))
    twist = a + r * 1.2 + .09 * np.sin(8*a - r) + .15*mist
    jets = (.5 + .5 * np.cos(13*twist + np.sin(31*a - r*3)))**7
    fire = np.exp(-r * (1.9 + .25 * np.cos(a*9))) * (1 + jets + mist)
    volume = np.sqrt(np.maximum(0, 1 - (r / .56)**2))
    im = np.zeros((n, n, 3), dtype=np.float32)
    add_tint(im, fire, (58, 213, 249))
    add_tint(im, np.exp(-r*r * .66), (0, 56, 57))
    add_tint(im, np.exp(-((r - .56 - .045*mist) / .041)**2), (117, 170, 160))
    add_tint(im, volume * (1 + mist*.58), (115, 133, 146))
    add_tint(im, np.exp(-r**2 * 9.8), (229, 203, 161))
    return rgb(im)


def lens(lf, radius):
    """Cámara orbital con resorte amortiguado. El centro es ortográfico.
    El gran angular comprime sólo la periferia, fuera de la zona de impactos.
    """
    impulse = max(0, lf - 23)
    rebound = .036 * math.exp(-impulse / 19) * math.sin(.32 * impulse)
    turn = .36 + .009 * lf + .03 * math.sin(lf * .035) + rebound
    elev = .29 + .13 * math.sin(.028 * lf)
    scale = (109 - 43 * sstep((lf - 36) / 102)) * (1 + .015 * math.sin(.08*lf) + rebound)
    right = np.array([math.sin(turn), 0, -math.cos(turn)])
    front = np.array([math.cos(turn)*math.cos(elev), math.sin(elev), math.sin(turn)*math.cos(elev)])
    matrix = np.stack((right, -np.cross(front, right), front), axis=1)

    def project(xyz):
        v = xyz @ matrix
        xy = v[..., :2] * scale
        dist = np.maximum(1e-9, np.linalg.norm(xy, axis=-1))
        direction = xy / dist[..., None]
        edge = 1 / np.sqrt((direction[..., 0]/842)**2 + (direction[..., 1]/304)**2 + 1e-14)
        start = (radius + .13) * scale
        span = np.maximum(1, edge - start)
        outer = start + span * np.tanh(np.maximum(0, dist-start) / span)
        uv = direction * np.minimum(dist, outer)[..., None] + np.array([960, 386])
        return uv, v[..., 2]

    return project, scale


def impact(scene, project, xyz, age, i):
    # El origen es exactamente a1_in[f_mínimo, i], incluso con la cámara en movimiento.
    center = project(xyz)[0]
    normal = xyz / np.linalg.norm(xyz)
    u = np.cross(normal, (0., 1., 0.))
    u /= np.linalg.norm(u)
    v = np.cross(normal, u)
    a = np.linspace(0, TAU, 88)
    tangent = np.cos(a[:, None])*u + np.sin(a[:, None])*v
    power = (1 - age / 17)**1.4
    for offset in (0, 3):
        if age < offset:
            continue
        ring = xyz + tangent * (.06 + .053 * (age - offset))
        line = project(ring)[0]
        scene.g.line(list(map(tuple, line)), fill=dim(PEACH, power * (1 if not offset else .62)), width=2)
    if age <= 6:
        screen_at(scene.light, flare((190, 107, 51), 68), *center)
    for k in range(10):
        angle = 2.4*k + i
        ray = (normal * (.58 + .2 * math.sin(k)) + math.cos(angle)*u + math.sin(angle)*v)
        speed = .032 + .014 * ((k + i) % 3)
        spark = xyz + np.array([[max(0, age - 2)], [age + .75]]) * speed * ray
        q = project(spark)[0]
        scene.g.line([tuple(q[0]), tuple(q[1])], fill=dim(AMBER, power), width=2)
    bead(scene, *center, PEACH, 8, power, 52)


def render_act1(scene, d, lf):
    shell = d["a1_shell_r"][0]
    project, scale = lens(lf, shell)
    cx, cy, r = 960, 386, shell * scale
    sphere = shell_texture()
    size = round(sphere.width * r / 256)
    screen_at(scene.light, sphere.resize((size, size), Image.Resampling.BILINEAR), cx, cy)
    # Círculos máximos a varias inclinaciones, con cara lejana más tenue.
    a = np.linspace(0, TAU, 230)
    for tilt, phase in ((.20, .10), (1.30, .57), (.87, 2.13)):
        aa = phase + lf*.002
        u = np.array([math.cos(aa), 0, math.sin(aa)])
        v = np.array([-math.sin(aa)*math.cos(tilt), math.sin(tilt), math.cos(aa)*math.cos(tilt)])
        xyz = shell * (np.cos(a[:, None])*u + np.sin(a[:, None])*v)
        uv, z = project(xyz)
        for j in range(0, len(uv)-1, 5):
            scene.g.line(list(map(tuple, uv[j:j+6])), fill=dim(ICE, .22 + .15*z[j]/shell), width=1)
    t = .87 + .06 * math.sin(lf * .135) + .08 * math.exp(-((lf - 35) / 11)**2)
    n = round(544 * t * (scale / 109)**.59)
    core = nucleus().resize((n, n), Image.Resampling.BILINEAR)
    screen_at(scene.light, core.rotate(.67 * lf, Image.Resampling.BILINEAR), cx, cy)
    # Destello anamórfico de la fuente.
    for j in range(1, 53):
        for side in (-1, 1):
            scene.g.line((cx + side*j*10, cy, cx + side*(j+1)*10, cy),
                         fill=dim(LIGHT, .84 * math.exp(-j/14)), width=2)
    stretch = round(24 * sstep((lf-45) / 75))
    for key, col, tail, length in (("a1_out", LIGHT, TEAL, 22+stretch),
                                   ("a1_in", AMBER, (245, 122, 50), 15+stretch//2)):
        p = d[key][max(0, lf-length):lf+1]
        uv, z = project(p)
        for i in np.argsort(z[-1]):
            lum = .64 + .36 * sstep((z[-1, i] + 3.5)/6)
            trail(scene.g, uv[:, i], tail, 4, lum)
            bead(scene, *uv[-1, i], col, 3.5+2.1*lum, lum, 30)
    for i, when in enumerate(d["impact_frame"]):
        age = lf - when
        if 0 <= age < 17:
            impact(scene, project, d["impact_xyz"][i], int(age), i)
    for x, col, name in ((74, LIGHT, "32 sondas salientes"), (400, AMBER, "18 sondas exteriores")):
        scene.g.line((x, 730, x+42, 730), fill=dim(col, .64), width=3)
        bead(scene, x+42, 730, col, 5)
        scene.text(x+60, 729, name, 23, col, "strong", "lm")
    scene.text(1848, 729, "Frontera teórica  r = 2m     /     Cáscara de la maqueta  r = 2,20 m",
               22, DUST, "normal", "rm", maxw=930)


# II ────────────────────────────────────────────────────────────────────────
EARTH_X, EARTH_Y, UNIT = 881, 412, 134
SAT_NAMES = ("Fermi/GBM", "Swift/BAT", "Suzaku/WAM", "Konus-Wind")


def orbital_view(p):
    # Vista casi polar. La dirección de avance +x coincide con la de la sombra.
    return np.stack((EARTH_X + UNIT * p[..., 0],
                     EARTH_Y - UNIT * (.105*p[..., 1] + math.sqrt(1-.105**2)*p[..., 2])), axis=-1)


@lru_cache(2)
def planet(r):
    """Esfera sombreada, terminador suave y halo azul inspirado en Rayleigh."""
    size = 2 * r + 2
    xx, yy = field(size, size)
    x, y = (xx - size/2) / r, (yy - size/2) / r
    r2 = x*x + y*y
    z = np.sqrt(np.maximum(0, 1-r2))
    sun = -.927*x - .21*y + .31*z
    daylight = np.clip((sun + .066) / .15, 0, 1)
    direct = np.maximum(sun, 0)**.64
    clouds = noise_map(size, size, 106, ((38, .52), (15, .23), (7, .23), (3, .18), (1, .07)))
    weather = np.clip((clouds+.18*np.cos(26*y+2.9*np.sin(5*x))) * 1.55, 0, 1)
    ground = np.zeros((size, size, 3), dtype=np.float32)
    add_tint(ground, .35 + .65*z, (10, 26, 49))
    add_tint(ground, direct, (16, 76, 137))
    add_tint(ground, np.clip(clouds * 2.5, 0, 1)*direct, (7, 56, 26))
    add_tint(ground, weather * (.035 + direct**1.5), (123, 127, 99))
    add_tint(ground, (1-z)**2.1 * (.4 + .6*daylight), (59, 129, 225))
    add_tint(ground, np.exp(-((sun+.01)/.083)**2), (20, 26, 44))
    add_tint(ground, (1-z)**6 * daylight, (226, 168, 97))
    mask = Image.fromarray((np.clip((1-np.sqrt(r2))*r+.5, 0, 1)*255).astype(np.uint8))
    return rgb(ground), mask


@lru_cache(2)
def atmosphere(r):
    # Perfil continuo de luz rasante. Más azul al borde, más tenue en la noche.
    n = 2 * (r + 55)
    xx, yy = field(n, n)
    dx, dy = xx-n/2, yy-n/2
    q = np.hypot(dx, dy)
    altitude = abs(q-r)
    sun = np.clip(.56-.42*dx/r-.13*dy/r, .15, 1)
    rim = np.zeros((n, n, 3), dtype=np.float32)
    add_tint(rim, sun*np.exp(-altitude/12), (23, 89, 173))
    add_tint(rim, sun*np.exp(-altitude/3.2), (75, 135, 188))
    add_tint(rim, sun*np.exp(-altitude**2/1.2), (215, 230, 255))
    return rgb(rim)


def earth(scene, r, lf):
    x, y = EARTH_X, EARTH_Y
    # La umbra es una guía en perspectiva, no una efeméride orbital.
    far = 1846
    cone = [(x, y-r), (far, y-r*.54), (far, y+r*.54), (x, y+r)]
    shade = ImageDraw.Draw(scene.base, "RGBA")
    shade.polygon(cone, fill=(0, 3, 10, 189))
    for a, b in ((0, 1), (3, 2)):
        shade.line((cone[a], cone[b]), fill=(*ROSE, 103), width=1)
    for f in (.28, .53, .79, 1):
        xx = x + (far-x)*f
        h = r * (1 - .46*f)
        shade.arc(ellipse(xx, y, h*.21, h), -90, 90, fill=(*ROSE, 35), width=1)
    # Las órbitas quedan por detrás del globo.
    phi = np.linspace(0, TAU, 220)
    for tilt, ratio in ((-.24, .58), (.32, .72)):
        dx, dy = 2.0*r*np.cos(phi), r*ratio*np.sin(phi)
        path = points(x+dx*math.cos(tilt)-dy*math.sin(tilt), y+dy*math.cos(tilt)+dx*math.sin(tilt))
        scene.b.line(path, fill=(42, 78, 101), width=1)
    body, mask = planet(r)
    # El halo queda fuera de la tierra. El disco opaco oculta cualquier traza posterior.
    scene.base.paste(body, (x - r - 1, y - r - 1), mask)
    scene.light.paste((0, 0, 0), (x - r - 1, y - r - 1, x + r + 1, y + r + 1), mask)
    scene.g.ellipse(ellipse(x, y, r), fill=(0, 0, 0))
    screen_at(scene.light, atmosphere(r), x, y)
    # Sólo se dibuja el hemisferio visible de la retícula.
    a = np.linspace(-math.pi/2, math.pi/2, 90)
    angle = -.31
    def gridline(dx, dy, strength):
        path = points(x+r*(dx*math.cos(angle)-dy*math.sin(angle)),
                      y+r*(dy*math.cos(angle)+dx*math.sin(angle)))
        shade.line(path, fill=(179, 238, 255, strength), width=1)
    for latitude in np.radians([-60, -40, -20, 0, 20, 40, 60]):
        gridline(np.sin(a)*math.cos(latitude), np.full_like(a, math.sin(latitude)), 73)
    for longitude in np.arange(-80, 100, 20):
        lon = math.radians((longitude + .095*lf + 90) % 180 - 90)
        gridline(np.cos(a)*math.sin(lon), np.sin(a), 74)


def satellite(scene, x, y, angle, color, lit):
    """Silueta de maqueta con dos paneles y un receptor luminoso."""
    def uv(a, b):
        return x + a*math.cos(angle)-b*math.sin(angle), y+a*math.sin(angle)+b*math.cos(angle)
    def quad(a, b, w, h, fill, edge):
        scene.b.polygon([uv(a,b), uv(a+w,b), uv(a+w,b+h), uv(a,b+h)], fill=fill, outline=edge)
    scene.b.line((uv(-31, 0), uv(31, 0)), fill=SOFT, width=3)
    for a in (-35, 13):
        quad(a, -7, 22, 14, (20, 55, 87), dim(color, .86))
        for j in range(1, 4):
            scene.b.line((uv(a+5.5*j, -7), uv(a+5.5*j, 7)), fill=(73, 114, 141))
        scene.b.line((uv(a, 0), uv(a+22, 0)), fill=BLUE)
    quad(-9, -10, 18, 20, (60, 55, 45), PEACH)
    scene.b.ellipse(ellipse(x, y, 8), fill=BG, outline=color, width=2)
    if lit:
        bead(scene, x, y, color, 5.5, 1, 39)
    else:
        scene.b.ellipse(ellipse(x, y, 3), fill=color)


def render_act2(scene, d, lf):
    r = round(UNIT * d["a2_earth_r"][0])
    plane = d["a2_wf"]
    head = EARTH_X + d["x_wavefront"][lf] * UNIT
    paths = orbital_view(plane[max(0, lf-12):lf+1])
    blocked = d["blocked"][lf]
    # La guía del frente queda interrumpida en la sombra, incluido su trazo vertical.
    if 60 < head < W-58:
        for sig in (-1, 1):
            inner = r + 6 if head >= EARTH_X-r else 0
            scene.g.line((head, EARTH_Y + sig*inner, head, EARTH_Y + sig*238),
                         fill=(104, 70, 41), width=1)
    for i in range(plane.shape[1]):
        if blocked[i]:
            continue
        x, y = paths[-1, i]
        power = sstep((W-38-x)/92) * sstep((x-32)/86)
        if power > .01:
            trail(scene.g, paths[:, i], AMBER, 4, power*.85)
            bead(scene, x, y, PEACH, 5.3, power, 33)
    earth(scene, r, lf)
    sats = orbital_view(d["a2_sats"][lf])
    for i, (x, y) in enumerate(sats):
        col = ROSE if i == 2 else AMBER if i == 3 else LIGHT
        age = lf - d["arrivals"].get(i, 1000)
        if 0 <= age < 27:
            for delay in (0, 4, 8):
                k = age - delay
                if 0 <= k < 19:
                    intensity = (1-k/19)**1.6
                    scene.g.ellipse(ellipse(x, y, 12+5*k), outline=dim(col, intensity), width=3)
            if age < 8:
                screen_at(scene.light, flare(dim(col, .78), 92), x, y)
        # Llamadas fuera del recorrido del frente y de la silueta de la Tierra.
        if i == 0:
            route, tx, ty, anchor = [(x+24, y-21), (x+107, 136), (1160, 136)], 1176, 134, "lm"
        elif i == 1:
            route, tx, ty, anchor = [(x-24, y-16), (x-104, 136), (628, 136)], 612, 134, "rm"
        elif i == 2:
            route, tx, ty, anchor = [(x+47, y), (1214, 409), (1260, 409)], 1278, 391, "lm"
        else:
            route, tx, ty, anchor = [(x, y+28), (x, 638), (x+22, 661)], 291, 663, "lm"
        scene.b.line(route, fill=dim(col, .6), width=2)
        # Los paneles de Fermi se orientan tangentes al limbo para dejarlo libre.
        fermi_angle = math.atan2(x-EARTH_X, EARTH_Y-y)
        satellite(scene, x, y, (fermi_angle, .31, -.18, -.27)[i], col, age >= 0)
        scene.text(tx, ty, SAT_NAMES[i], 28, col, "strong", anchor, shadow=True)
    scene.text(1278, 435, "GRB 060614 oculto  ·  −42,11°", 23, INK, "normal", "lm", shadow=True)
    scene.text(1848, 698, "El frente avanza hacia la derecha  →", 22, PEACH, "normal", "rt")


# III ───────────────────────────────────────────────────────────────────────
def binary_centers(t):
    # Espiral de aproximación ilustrada, independiente de la estadística GWTC.
    u = np.clip(t / 106., 0, 1)
    lock = u*u*(3-2*u)
    phase = -.56 + 1.8*u + 3.1*u**3
    radius = 224 * (1 - lock**1.58)
    dx = radius * np.cos(phase)
    dy = .44 * radius * np.sin(phase)
    return np.stack([np.stack((560-dx, 397-dy), axis=-1),
                     np.stack((560+dx, 397+dy), axis=-1)], axis=-2)


def wave_ribbons(scene, lf, centers, merged):
    """Dos familias de frentes suaves. El dibujo a doble resolución evita dientes."""
    w, h = 1040, 482
    left, top = 54, 153
    silk = Image.new("RGB", (2*w, 2*h))
    g = ImageDraw.Draw(silk)
    theta = np.linspace(0, 4.9 * math.pi, 430)
    phase = lf*.037 + .00063*lf**2
    for j, (x, y) in enumerate(centers):
        main = (AMBER, LIGHT)[j]
        for band in range(9):
            a = theta + phase + j*math.pi + band*.058
            radius = (48 + 19.4 * theta + 5.9 * band) * (.75 + .30*merged)
            rx = radius * (1 + .038*np.sin(3*a + phase))
            dx, dy = rx*np.cos(a), rx*.47*np.sin(a)
            px = 2*(x-left + dx - .18*dy)
            py = 2*(y-top + dy + .095*dx)
            for k in range(0, len(a)-1, 14):
                light = (.12 + .47*math.exp(-band*.59)) * (1 - k/len(a))**.85
                g.line(points(px[k:k+15], py[k:k+15]), fill=dim(main, light),
                       width=4 if band == 0 else 2)
    # Un anillo exterior armoniza las dos ondas al unirse las siluetas.
    for j in range(4):
        rr = 304 + 34*j + 15*math.sin(lf*.04)
        g.ellipse(ellipse(2*(560-left), 2*(397-top), 2*rr, rr*.95),
                  outline=dim(ICE, .19-.033*j), width=2)
    smooth = silk.resize((w, h), Image.Resampling.LANCZOS)
    scene.light.paste(smooth, (left, top))


@lru_cache(3)
def black_disk(color):
    # El aro y su asimetría de brillo son ilustrativos.
    x, y = field(320, 320)
    x, y = (x-160)/70, (y-160)/70
    r, phi = np.hypot(x, y), np.arctan2(y, x)
    edge = np.exp(-np.abs(r-1) * 6.5)
    caustic = (.5 + .5*np.cos(phi + 1.9))**2
    im = np.zeros((320, 320, 3), dtype=np.float32)
    add_tint(im, edge * (.28 + .66*caustic), color)
    add_tint(im, np.exp(-((r-1)/.036)**2), INK)
    add_tint(im, np.exp(-((r-1.13)/.019)**2) * caustic, color)
    add_tint(im, np.exp(-np.abs(r-1)*2.6)*caustic, dim(color, .38))
    return rgb(im)


def black_hole(scene, xy, radius, col):
    x, y = xy
    if radius < 1:
        return
    w = max(4, round(320 * radius / 70))
    disk = black_disk(col).resize((w, w), Image.Resampling.BILINEAR)
    scene.b.ellipse(ellipse(x, y, radius*.995), fill=(1, 3, 6))
    ImageDraw.Draw(scene.light).ellipse(ellipse(x, y, radius*.99), fill=(0, 0, 0))
    screen_at(scene.light, disk, x, y)


def rotor_positions(quats, times):
    """Cada orientación (x,y,z,w) gira su vector inicial, sin interpolar las muestras."""
    i = np.arange(28)
    phi = TAU*(i % 7)/7 + .34*((i//7) % 2)
    radius = np.where(i % 14 < 7, 124., 181.)
    v = np.stack((radius*np.cos(phi), 12*(i%3 - 1), radius*np.sin(phi)), axis=1)
    u = quats[:, :, :3]
    rotated = v + 2*np.cross(u, np.cross(u, v) + quats[:, :, 3:] * v)
    px = rotated[..., 0] + .08*rotated[..., 1]
    py = .51*rotated[..., 2] - .57*rotated[..., 1] + .09*rotated[..., 0]
    centers = binary_centers(times)[:, i//14]
    expansion = 1 + .47 * np.clip((times - 52) / 60, 0, 1)
    return centers + np.stack((px, py), axis=-1) * expansion[:, None, None]


def xrt_sketch(scene, lf):
    # Esquema cualitativo sin tiempos ni brillos de una ráfaga individual.
    x0, y0, x1, y1 = 1210, 254, 1834, 567
    scene.text(1202, 104, "Swift/XRT · 55 ráfagas gamma", 34, INK, "title", maxw=642)
    scene.text(1204, 171, "Tendencia esquemática Swift/XRT", 25, LIGHT, "strong")
    scene.text(1207, 218, "Destello gamma", 21, PEACH, "normal")
    scene.text(1834, 218, "Estela en rayos X", 21, LIGHT, "normal", "rt")
    scene.b.line((x0, y0, x0, y1, x1, y1), fill=BLUE, width=2)
    cut = x0 + .235*(x1 - x0)
    dashed(scene.b, cut, y0, cut, y1, BLUE, 13)
    for j in range(1, 4):
        y = y0 + (y1 - y0) * j/4
        scene.b.line((x0+1, y, x1, y), fill=FAINT)
    x = np.linspace(0, 1, 365)
    # Dos fases de distinto color para no atribuir el destello gamma a XRT.
    u = np.maximum(x - .235, 0)
    prompt = .74*np.exp(-((x-.071)/.023)**2) + .24*np.exp(-((x-.14)/.031)**2)
    level = .095 + .33 * np.exp(-u*3.6) + prompt
    level *= 1 - np.exp(-x * 13)
    level = level / level.max() * .945
    xy = np.column_stack((x0+x*(x1-x0), y1-level*(y1-y0)))
    split = int(np.searchsorted(x, .235))
    active = round((len(x)-1) * (1-(1-min(1, lf/96))**2))
    for start, end, color in ((0, split, AMBER), (split, len(x)-1, LIGHT)):
        part = xy[start:end+1]
        scene.b.line(list(map(tuple, part)), fill=dim(color, .39), width=2)
        stop = min(end, active)
        if stop > start:
            path = list(map(tuple, xy[start:stop+1]))
            shape = [(path[0][0], y1)] + path + [(path[-1][0], y1)]
            ImageDraw.Draw(scene.base, "RGBA").polygon(shape, fill=(*color, 21))
            scene.g.line(path, fill=color, width=4, joint="curve")
    bead(scene, *xy[active], AMBER if active < split else LIGHT, 6, 1, 42)
    scene.text(x1, 587, "tiempo →", 20, SOFT, "normal", "rt")
    scene.text(1206, 685, "49/55", 58, LIGHT, "title", "lm")
    scene.text(1400, 684, "persisten en rayos X > 10³ s", 28, DUST, "strong", "lm", maxw=442)


def render_act3(scene, d, lf):
    scene.b.line((1140, 92, 1140, 734), fill=(78, 128, 144), width=2)
    scene.text(73, 104, "GWTC · 339 fusiones BBH", 34, INK, "title")
    merged = sstep((lf-79) / 28)
    centers = binary_centers(np.asarray(lf))
    wave_ribbons(scene, lf, centers, merged)
    for j, col in enumerate((AMBER, LIGHT)):
        black_hole(scene, centers[j], (1-merged)*(50 + 4*j), col)
    if merged:
        black_hole(scene, (560, 397), 77*math.sqrt(merged), PEACH)
    times = np.arange(max(0, lf-9), lf+1)
    uv = rotor_positions(d["a3_quat"][times], times)
    for i in range(28):
        col = AMBER if i < 14 else LIGHT
        trail(scene.g, uv[:, i], col, 3, .78)
        bead(scene, *uv[-1, i], col, 5, 1, 26)
    scene.text(74, 652, "339/339  ·  Cota de masa de Hawking (sin espín inicial)", 24, LIGHT, "strong", maxw=660)
    scene.text(1088, 652, "Criterio de correlación ≥ 0,25", 22, PEACH, "normal", "rt")
    scene.text(74, 702, "ρ < 1 y χ_crit ≥ 0,85 · χ_eff–η_tilde (n=330): ρ_s = +0,2246 (FALLA)",
               26, INK, "strong", maxw=1030)
    xrt_sketch(scene, lf)


# IV ───────────────────────────────────────────────────────────────────────
WALL, HORIZON = 2.65, .15
GAMMA_VISUAL = .78  # Sólo luminosidad de la maqueta, no una estimación de GWOSC.
THRESHOLD_V3 = 5.8  # Guía del render v3. El JSON del piloto no publica el corte.


def echo_x(x):
    return 488 + (368 / WALL)*x


def echo_y(y):
    return 369 - (y-.75)*79


def gr_x(x):
    return 578 + (x-HORIZON)*194


def gr_y(y):
    return 696 - (y+3.25)*76


@lru_cache(1)
def chamber_lights():
    x, y = field(856, 600)
    x, y = x + 62, y+134
    im = np.zeros((600, 856, 3), dtype=np.float32)
    for pos in (echo_x(-WALL), echo_x(WALL)):
        h = np.clip(1 - ((y-272)/132)**10, 0, 1)
        add_tint(im, np.exp(-np.abs(x-pos)/24) * h, (83, 39, 12))
        add_tint(im, np.exp(-np.abs(x-pos)/4) * h, (145, 101, 48))
    dist = gr_x(HORIZON)-x
    h = np.clip(1-((y-602)/126)**10, 0, 1)
    add_tint(im, np.exp(-np.abs(dist)/5.7) * h, (53, 134, 145))
    add_tint(im, (dist > 0) * np.exp(-np.abs(dist)/67) * h, (9, 51, 63))
    return rgb(im)


def chambers(scene, d, lf):
    scene.text(74, 103, "Cavidad reflectante", 33, INK, "title")
    scene.text(897, 108, "γ > 0    /    destellos γ^k", 23, AMBER, "strong", "rt")
    scene.text(74, 445, "Absorción pura", 33, INK, "title")
    scene.text(897, 451, "γ = 0    /    sin rebote", 23, LIGHT, "strong", "rt")
    scene.b.line((74, 418, 896, 418), fill=BLUE)
    scene.light.paste(chamber_lights(), (62, 134))
    for wall in (-WALL, WALL):
        x = echo_x(wall)
        ImageDraw.Draw(scene.light).line((x, 154, x, 389), fill=PEACH, width=4)
        for y in range(158, 388, 12):
            s = 1 if wall > 0 else -1
            scene.b.line((x+s*6, y, x+s*17, y+7), fill=(101, 72, 48), width=2)
    echo = d["a4_echo"]
    for i, events in enumerate(d["echo_frames"]):
        path = echo[max(0, lf-12):lf+1, i]
        xy = np.column_stack((echo_x(path[:, 0]), echo_y(path[:, 1])))
        k = np.searchsorted(events, lf, side="right")
        power = GAMMA_VISUAL**k
        y = xy[-1, 1]
        scene.b.line((122, y, 854, y), fill=(54, 46, 45))
        trail(scene.g, xy, AMBER, 5, power)
        bead(scene, *xy[-1], PEACH, 6, power)
        if k == 0:
            continue
        t_hit = events[k-1]
        age = lf - t_hit
        if age < 21:
            wall = math.copysign(WALL, echo[t_hit, i, 0])
            x = echo_x(wall)
            flash = power * (1-age/21)**1.6
            # La pared emite en la ordenada del contacto; el centro conserva su x.
            scene.g.line((x, y, echo_x(echo[t_hit, i, 0]), y), fill=dim(AMBER, flash), width=3)
            for lag in (0, 4):
                if age >= lag:
                    width = 5 + 3.5*(age-lag)
                    scene.g.ellipse(ellipse(x, y, width, .60*width), outline=dim(PEACH, flash), width=2)
            if age < 8:
                screen_at(scene.light, flare(dim(AMBER, .85*flash), 58), x, y)
            bead(scene, x, y, INK, 7, flash)

    # a4_gr se frena ANTES de x=0,15 en el NPZ. Sólo la luz difusa se
    # prolonga hasta la línea didáctica; nunca se inventa un impacto de Jolt.
    horizon = gr_x(HORIZON)
    scene.g.line((horizon, 495, horizon, 718), fill=LIGHT, width=3)
    scene.text(622, 567, "Guía x = 0,15", 26, LIGHT, "strong")
    scene.text(623, 622, "Atenuación mecánica", 21, SOFT)
    for i in range(d["a4_gr"].shape[1]):
        raw = d["a4_gr"][max(0, lf-18):lf+1, i]
        xy = np.column_stack((gr_x(raw[:, 0]), gr_y(raw[:, 1])))
        x, y = xy[-1]
        scene.b.line((120, y, horizon-3, y), fill=(23, 58, 68))
        fade = sstep((lf - 17 - (7-i)*3) / 44)
        trail(scene.g, xy, TEAL, 4, .91*(1-fade))
        for j in range(14):
            advance = (lf - 22 - (7-i)*3 - j*1.75)/38
            if 0 < advance < 1:
                xx = x + (horizon-x)*sstep(advance)
                yy = y + 3.1*math.sin(i*2.1+j*6.8+advance*4)
                strength = math.sin(advance*math.pi)**1.25 * .52
                scene.g.line((xx-9, yy, xx, yy), fill=dim(LIGHT, strength), width=2)
        bead(scene, x, y, LIGHT, 5, 1-fade)


def diamond(pen, x, y, r, col):
    pen.polygon([(x-r, y), (x, y-r), (x+r, y), (x, y+r)], fill=col)


def pilot_graph(scene, d, lf):
    # Un mismo par de ejes para las 111 muestras reales y las dos calibraciones.
    x0, x1, y0, y1 = 1050, 1835, 204, 634
    lams, rhos = d["profile"].T
    def x_at(lam):
        return x0 + (lam-lams[0])/(lams[-1]-lams[0])*(x1-x0)
    def y_at(rho):
        return y1 - (rho / 10.5) * (y1-y0)

    scene.b.line((945, 92, 945, 735), fill=(78, 128, 144), width=2)
    scene.text(986, 102, d["event"] + "  ·  piloto 5B", 33, INK, "title")
    scene.g.line((988, 167, 1023, 167), fill=LIGHT, width=4)
    scene.text(1035, 166, "Perfil real", 21, LIGHT, "strong", "lm")
    diamond(scene.g, 1204, 167, 8, AMBER)
    scene.text(1225, 166, "Eco inyectado   ·   Λ recuperada / inyectada", 21, PEACH, "strong", "lm")
    for tick in (0, 2, 4, THRESHOLD_V3, 8, 10.5):
        y = y_at(tick)
        col = ROSE if tick == THRESHOLD_V3 else SOFT
        if tick == THRESHOLD_V3:
            dashed(scene.b, x0, y, x1, y, dim(ROSE, .82), step=15, width=2)
            scene.text(x1, y-12, "Umbral bilateral · guía v3", 20, ROSE, "normal", "rb")
        else:
            scene.b.line((x0, y, x1, y), fill=FAINT if tick else BLUE)
        scene.text(x0-14, y, decimal(tick, 1 if tick % 1 else 0), 20, col, "mono", "rm")
    for tick in (60, 148, 240, 340, 420, 500):
        x = x_at(tick)
        scene.b.line((x, y1, x, y1+7), fill=SOFT, width=2)
        scene.text(x, y1+15, str(tick), 20, DUST, "mono", "mt")
    scene.b.line((x0, y0, x0, y1), fill=BLUE, width=2)
    scene.text(986, 227, "ρ", 23, ICE, "strong", "mt")
    scene.text(x1, 715, "Retardo Λ  (en unidades de t_M)", 21, DUST, "normal", "rm")
    scene.text(988, 715, "Λ de 60 a 500", 21, SOFT, "normal", "lm")
    # No se filtra, suaviza ni recorta el perfil observado.
    actual = points(x_at(lams), y_at(rhos))
    n = round(1 + (len(actual)-1) * (1-(1-min(1, lf/84))**2))
    scene.b.line(actual, fill=dim(LIGHT, .43), width=2)
    scene.g.line(actual[:n], fill=LIGHT, width=3, joint="curve")
    if n < len(actual):
        bead(scene, *actual[n-1], LIGHT, 4)
    lam, rho = d["peak"]
    x, y = x_at(lam), y_at(rho)
    bead(scene, x, y, LIGHT, 6, 1, 36)
    scene.g.line((x+10, y, x+43, y), fill=TEAL, width=2)
    scene.text(x+57, y, f"ρ_max = {decimal(rho)}    ·    Λ = {lam:.0f}", 23, LIGHT, "strong", "lm")
    for j, (best, target, rho) in enumerate(d["injections"]):
        x, y = x_at(best), y_at(rho)
        age = lf - (9 + 11*j)
        col = mix((123, 98, 72), AMBER, sstep(age/6))
        if 0 <= age < 20:
            scene.g.ellipse(ellipse(x, y, 10 + age*1.45), outline=dim(AMBER, 1-age/20), width=2)
        screen_at(scene.light, flare(dim(col, .5), 43), x, y)
        diamond(scene.g, x, y, 10, col)
        diamond(scene.g, x, y, 4, INK)
        scene.text(x+30, y, f"ρ = {decimal(rho)}   ·   Λ = {best} / {target}",
                   24, PEACH, "strong", "lm", maxw=410)


def render_act4(scene, d, lf):
    chambers(scene, d, lf)
    pilot_graph(scene, d, lf)


# V ────────────────────────────────────────────────────────────────────────
def constellation(raw, lf):
    """Los 21 cuerpos guían la convergencia. La corona final es una composición."""
    close = sstep(lf / 94)
    i = np.arange(21)
    angle = TAU*i/21
    # Acotamos el desorden inicial para preservar el espacio de lectura central.
    angle += (.10*np.sin(raw[:, 2]*2) + .28) * (1-close) - math.pi/2
    scatter = np.tanh(np.linalg.norm(raw, axis=1)-2.4)
    rx = 522 + (1-close)*(151 + 84*scatter)
    ry = 228 + (1-close)*(34 + 26*np.sin(1.85*raw[:, 1]))
    xx = 960 + rx*np.cos(angle)
    yy = 390 + ry*np.sin(angle) + 12*(1-close)*np.tanh(raw[:, 2])
    return np.stack((xx, yy), axis=1)


@lru_cache(1)
def astrolabe():
    """Grabado fino sobre el cielo. La escala se limita al exterior del título."""
    layer = Image.new("RGB", (W*2, STAGE*2))
    g = ImageDraw.Draw(layer)
    cx, cy = 1920, 780
    for rx, ry, c in ((466, 195, (26, 69, 74)), (481, 205, (39, 88, 94)),
                      (522, 228, (56, 118, 117)), (563, 256, (44, 89, 94)),
                      (584, 266, (33, 57, 78))):
        g.ellipse(ellipse(cx, cy, rx*2, ry*2), outline=c, width=2)
    for j in range(216):
        a = TAU*j/216
        u, v = math.cos(a), math.sin(a)
        length = 19 if j % 18 == 0 else 9 if j % 3 == 0 else 4
        color = (126, 108, 73) if j % 18 == 0 else (54, 96, 97)
        g.line((cx+1132*u, cy+516*v, cx+(1132+2*length)*u, cy+(516+2*length)*v),
               fill=color, width=3 if length > 10 else 2)
    a = np.linspace(0, TAU, 640)
    for s in (-1, 1):
        dx = 718*np.cos(a)
        dy = 201*np.sin(a) + s*.213*dx
        g.line(points(cx+2*dx, cy+2*dy), fill=(28, 69, 83), width=2)
        g.line((cx+s*1206, cy, cx+s*1590, cy), fill=(55, 101, 107), width=2)
        for k in range(1, 4):
            x = cx+s*(1250+40*k)
            g.line((x, cy-7*k, x, cy+7*k), fill=(74, 115, 123), width=2)
    return layer.resize((W, STAGE), Image.Resampling.LANCZOS)


def render_act5(scene, d, lf):
    scene.light.paste(astrolabe())
    xy = constellation(d["a5_nodes"][lf], lf)
    close = sstep(lf/94)
    for j, (x, y) in enumerate(xy):
        # La secuencia intercalada evita sectores de gráfica circular.
        for offset, color in ((3, (27, 65, 77)), (2, (43, 87, 96)), (1, (85, 148, 143))):
            other = xy[(j+offset) % 21]
            scene.g.line(((x, y), tuple(other)), fill=color, width=1 if offset > 1 else 2)
        a = TAU*j/21 - math.pi/2
        tip = (960 + 564*math.cos(a), 390 + 257*math.sin(a))
        scene.g.line(((x, y), tip), fill=(45, 95, 101), width=1)
    for j, (x, y) in enumerate(xy):
        col = LIGHT if (j*10) % 21 < 12 else AMBER
        pulse = (1-close)*(.5+.5*math.sin(j*1.73 - .19*lf))
        scene.g.ellipse(ellipse(x, y, 13 + pulse*6), outline=dim(col, .63), width=2)
        screen_at(scene.light, flare(dim(col, .43), 47), x, y)
        bead(scene, x, y, col, 6.7 + pulse*2, 1.0, 24)
    scene.g.line((837, 279, 937, 279), fill=dim(PEACH, .6))
    scene.g.line((983, 279, 1083, 279), fill=dim(PEACH, .6))
    diamond(scene.g, 960, 279, 6, AMBER)
    scene.text(960, 349, "21 / 21 SUITES", 80, INK, "title", "mm", shadow=True)
    scene.text(960, 437, "0 agujeros blancos confirmados", 39, PEACH, "strong", "mm", shadow=True)
    scene.text(960, 503, "GitHub  ·  Zenodo  ·  Lean 4", 26, LIGHT, "mono", "mm", shadow=True)
    scene.text(960, 721, "Un nodo por suite  ·  Colores decorativos", 21, SOFT, "normal", "mm")


RENDERERS = (render_act1, render_act2, render_act3, render_act4, render_act5)


def render_frame(gf, data):
    if not 0 <= gf < TOTAL_FRAMES:
        raise IndexError(gf)
    # Congelamos todas las capas, incluidos cursores, estrellas y progreso.
    shown = min(gf, HOLD)
    index = next(i for i, (s, e, _) in enumerate(ACTS) if s <= shown < e)
    lf = shown - ACTS[index][0]
    scene = Scene()
    RENDERERS[index](scene, data, lf)
    return scene.finish(index, lf)


def contact_tile(sheet, frame, k):
    row, col = divmod(k, 2)
    tile = frame.resize((640, 360), Image.Resampling.LANCZOS)
    sheet.paste(tile, (col * 640, row * 360))


def preview():
    start = perf_counter()
    data = read_inputs()
    sheet = Image.new("RGB", (1280, 1800), BG)
    render_time = 0.
    for k, gf in enumerate(KEY_FRAMES):
        t = perf_counter()
        frame = render_frame(gf, data)
        render_time += perf_counter() - t
        contact_tile(sheet, frame, k)
    sheet.save(PREVIEW_PATH, compress_level=4)
    elapsed = perf_counter() - start
    print(f"{PREVIEW_PATH.name} | {sheet.width}x{sheet.height} | {len(KEY_FRAMES)} cuadros")
    print(f"Tiempo medio por cuadro: {render_time / len(KEY_FRAMES):.4f} s/cuadro")
    print(f"Con lectura, montaje y PNG: {elapsed / len(KEY_FRAMES):.4f} s/cuadro ({elapsed:.3f} s)")


def srt_time(frame):
    ms = round(frame * 1000 / FPS)
    sec, ms = divmod(ms, 1000)
    minutes, sec = divmod(sec, 60)
    return f"00:{minutes:02}:{sec:02},{ms:03}"


def write_srt():
    captions = (
        "¿Qué huella dejaría un agujero blanco?\nPhysika es una analogía mecánica ilustrativa.",
        "0/127 cortes abruptos sostenidos.\n70/70 controles favorecen la demora geométrica.",
        "GWTC: 339/339 con ρ < 1 y χ_crit ≥ 0,85.\nOtra muestra: 49/55 ráfagas con rayos X > 10³ s.",
        "0/16 candidatos bilaterales. 10/16 medibles.\nEcos inyectados: 8/8 en 5B y 5/8 fuertes en 5C.",
        "42 hipótesis. 24 cumplen, 12 fallan, 4 indet. y 2 rev./corr.\n0 agujeros blancos confirmados.",
    )
    blocks = [f"{k+1}\n{srt_time(s)} --> {srt_time(e)}\n{captions[k]}\n"
              for k, (s, e, _) in enumerate(ACTS)]
    SRT_PATH.write_text("\n".join(blocks), encoding="utf-8")


def export_movie():
    """Exportación independiente de la vista previa. Mantiene capítulos, SRT y metadatos."""
    start = perf_counter()
    data = read_inputs()
    for path in (MP4_PATH, SRT_PATH, CONTACT_PATH, META_RENDER_PATH):
        path.parent.mkdir(parents=True, exist_ok=True)
    meta = VIDEO_DIR / "chapters_v4.ffmeta"
    chapters = [
        ";FFMETADATA1", "title=VIDA Pathfinder & Quantum — Evidencia observacional y Lean 4",
        "artist=Miguel Elías Flores (México)",
        "comment=v4. Physika 0.2.0 (Jolt 5.7.0) es una analogía mecánica ilustrativa. "
        "No resuelve ecuaciones de Einstein, métricas de Vaidya o Schwarzschild ni mecánica cuántica.",
    ]
    for s, e, name in ACTS:
        chapters.extend(("[CHAPTER]", f"TIMEBASE=1/{FPS}", f"START={s}", f"END={e}", f"title={name}"))
    meta.write_text("\n".join(chapters) + "\n", encoding="utf-8")
    tmp_mp4 = MP4_PATH.with_suffix(".tmp.mp4")
    cmd = [
        "ffmpeg", "-hide_banner", "-loglevel", "error", "-y",
        "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", f"{W}x{H}", "-framerate", str(FPS),
        "-i", "pipe:0", "-i", str(meta),
        "-map", "0:v:0", "-map_metadata", "1", "-map_chapters", "1", "-an",
        "-vf", "scale=in_range=full:out_range=tv:out_color_matrix=bt709,format=yuv420p",
        "-colorspace", "bt709", "-color_primaries", "bt709", "-color_trc", "bt709",
        "-c:v", "libx264", "-threads", "2", "-preset", "fast", "-crf", "16",
        "-g", "48", "-keyint_min", "24", "-movflags", "+faststart", str(tmp_mp4),
    ]
    sheet = Image.new("RGB", (1280, 1800), BG)
    flags = getattr(subprocess, "CREATE_NO_WINDOW", 0) | getattr(subprocess, "IDLE_PRIORITY_CLASS", 0)
    try:
        with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL,
                              creationflags=flags) as proc:
            for gf in range(TOTAL_FRAMES):
                if gf <= HOLD:
                    frame = render_frame(gf, data)
                    pixels = frame.tobytes()
                if gf in KEY_FRAMES:
                    contact_tile(sheet, frame, KEY_FRAMES.index(gf))
                proc.stdin.write(pixels)
                if (gf + 1) % 144 == 0:
                    print(f"v4 | {gf+1}/{TOTAL_FRAMES} cuadros", flush=True)
            proc.stdin.close()
            if proc.wait() != 0:
                raise RuntimeError(f"FFmpeg terminó con código {proc.returncode}")
        os.replace(tmp_mp4, MP4_PATH)
    finally:
        meta.unlink(missing_ok=True)
        tmp_mp4.unlink(missing_ok=True)
    write_srt()
    sheet.save(CONTACT_PATH, compress_level=5)
    info = {
        "version": "v4", "mp4": MP4_PATH.name, "bytes": MP4_PATH.stat().st_size,
        "sha256": hashlib.sha256(MP4_PATH.read_bytes()).hexdigest(),
        "width": W, "height": H, "fps": FPS, "frames": TOTAL_FRAMES,
        "duration_s": TOTAL_FRAMES / FPS, "contact_sheet": CONTACT_PATH.name,
        "s_per_frame": round((perf_counter()-start) / TOTAL_FRAMES, 5),
    }
    META_RENDER_PATH.write_text(json.dumps(info, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(info, indent=2, ensure_ascii=False))


def main():
    parser = argparse.ArgumentParser(description="V.I.D.A. Pathfinder · cortometraje v4 de 30 s")
    parser.add_argument("--preview-only", action="store_true",
                        help="Renderizar únicamente los diez cuadros clave en una hoja PNG")
    args = parser.parse_args()
    if args.preview_only:
        preview()
    else:
        export_movie()


if __name__ == "__main__":
    main()

