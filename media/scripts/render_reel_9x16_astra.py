"""VIDA Pathfinder & Quantum · película vertical y muda de 30 segundos.

python -B render_reel_9x16_astra.py --preview-only

Los datos viven junto a este archivo. La vista previa sólo guarda una hoja
de contacto. En modo completo el vídeo fluye por una tubería hacia FFmpeg.
Las escenas Physika son analogías mecánicas de cuerpos rígidos.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

import numpy as np
from PIL import Image, ImageChops, ImageDraw, ImageFilter, ImageFont

HERE = Path(__file__).resolve().parent
DATA_DIR = HERE
W, H, FPS, FRAMES = 1080, 1920, 24, 720
SAFE = (56, 220, 930, 1555)
CX = 493
CARD = (56, 1138, 930, 1496)
CODE = (82, 1202, 908, 1432)
SAMPLES = (36, 128, 180, 282, 336, 428, 480, 572, 624, 704)
TILE = (432, 768)
BILINEAR = Image.Resampling.BILINEAR
TAU = 2 * math.pi
BG, INK, DUST = (4, 6, 12), (247, 241, 222), (169, 186, 196)
LIGHT, TEAL, ICE = (154, 237, 221), (62, 178, 174), (208, 249, 241)
AMBER, ORANGE, ROSE = (255, 187, 104), (249, 121, 61), (232, 112, 104)
PEACH, STEEL, LINE = (255, 221, 176), (121, 160, 178), (44, 70, 83)
ENGINE = "Physika 0.2.0 (Jolt 5.7.0)"
GLYPHS = "ℝℕ∑∈∀∃↔∧≤≠¬αβγηθρλχ₁₂⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻₊₋−·×→"


@dataclass(frozen=True)
class Act:
    start: int
    stop: int
    tag: str
    headline: tuple[str, str]
    credit: str
    file: str
    theorem: str
    subtitles: tuple[str, str]


# Los bloques, incluidos los puntos suspensivos del segundo, se cotejan con
# el documento autorizado. Los saltos de maquetación se aplican después.
ACTS = (
    Act(0, 144, "01 / VIDA QUANTUM",
        ("¿Qué huellas dejaría", "un agujero blanco?"), "VIDA Quantum",
        "VidaQuantumCompleta.lean",
        """theorem clic_exterior_no_llega {r m : ℝ → ℝ} {a b : ℝ}
    (detector : 2*m a ≤ r a) (hr : 0 < r b)
    (blanca : 0 < Blanca.exterior (r b) ∧ 0 < Blanca.interiorLuz (m b) (r b)) :
    ¬ Blanca.tramo r m a b""",
        ("¿Qué huellas dejaría\nun agujero blanco?",
         "En Vaidya saliente la luz escapa.\nUn aviso exterior no entra.")),
    Act(144, 300, "02 / CORTE TRIPLE · ATFUNCTIONS",
        ("127 ráfagas visibles.", "0 cortes abruptos sostenidos."), "ISAS/JAXA",
        "CorteTriple.lean",
        """theorem cancela_emision_triple (e bA bB bC ηA ηB ηC : ℝ) :
    (llegada e bA ηA - llegada e bB ηB = (bB - bA) + (ηA - ηB)) ∧ ...""",
        ("127 ráfagas con elevación > 5°.\nNingún corte abrupto sostenido.",
         "70/70 controles favorecen\nla demora geométrica.")),
    Act(300, 444, "03 / SWIFT/XRT · GWTC",
        ("Dos poblaciones distintas.", "Persiste la emisión en rayos X."), "UKSSDC · LVK/GWOSC",
        "Nivel45Blanco.lean",
        """theorem supervivencia_xrt_niega_cese_bolometrico (G X : ℝ)
    (hG : G = 0) (hX : 0 < X) :
    0 < G + X ∧ G + X ≠ 0""",
        ("En Swift/XRT, 49/55 ráfagas persisten\nmás de 10³ s en rayos X.",
         "En otra población, 339/339 BBH cumplen\nρ < 1 y χ_crit ≥ 0,85.")),
    Act(444, 588, "04 / ECOS POST-HORIZONTE",
        ("16 fusiones estudiadas.", "0 candidatos bilaterales."), "LVK/GWOSC",
        "EcosHorizonte.lean",
        """theorem absorcion_pura_sin_ecos (K : ℕ) (γ : ℝ) (hγ : γ = 0) :
    (∀ k : ℕ, 1 ≤ k → γ ^ k = 0) ∧
    ∑ k ∈ Finset.range (K + 1), (γ ^ 2) ^ k = 1""",
        ("En 16 fusiones reales no se encontró\nningún eco bilateral.",
         "Se recuperaron 8/8 inyecciones en 5B\ny 5/8 fuertes en 5C.")),
    Act(588, 720, "05 / PROTOCOLO DESTINO",
        ("42 hipótesis.", "0 confirmados."), "VIDA Pathfinder",
        "StackingEcos.lean",
        """theorem no_identificabilidad_global_por_pila_nula
    {α β : Type*} (t₁ t₂ : α) (obs : α → β) (P : α → Prop)
    (hobs : obs t₁ = obs t₂) (hP₁ : P t₁) (hP₂ : ¬ P t₂) :
    ¬ ∃ dec : β → Bool, ∀ t : α, dec (obs t) = true ↔ P t""",
        ("42 hipótesis. 168 declaraciones\nen Lean 4. Revisión abierta.",
         "Resultado indeterminado.\n0 agujeros blancos confirmados.")),
)


WARM = tuple(k for act in ACTS for k in (
    act.start, act.start + (act.stop-act.start)//3,
    act.start + 2*(act.stop-act.start)//3, act.stop-1))


def check(ok, message):
    """Estas comprobaciones siguen activas aunque se use Python con -O."""
    if not ok:
        raise ValueError(message)


def decimal(x, places=2):
    return f"{x:.{places}f}".replace(".", ",")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_json(name):
    return json.loads((DATA_DIR / name).read_text(encoding="utf-8-sig"))


@dataclass
class Sources:
    tracks: dict
    profile: np.ndarray
    real: dict
    injections: tuple
    summary: dict


def load_sources():
    facts = (DATA_DIR / "FACTS_GROUND_TRUTH.md").read_text(encoding="utf-8-sig")
    blocks = re.findall(r"`([\w.]+\.lean)`[^\n]*\n```lean\n(.*?)\n```", facts, re.S)
    check(blocks == [(a.file, a.theorem) for a in ACTS],
          "El nombre o el texto literal de un teorema difiere de FACTS_GROUND_TRUTH.md")
    for key in ("21/21", "0 sorryAx", "v4.37.0-rc1", "H1 = 0,356", "L1 = 6,378",
                "GW190521_074359-v2", "espín inicial nulo", "GRB 140521A", ENGINE):
        check(key in facts, f"Falta sustento en FACTS_GROUND_TRUTH.md para {key}")

    meta = read_json("physika_simulacion_meta.json")
    check((meta["motor"], meta["fps"], meta["cuadros_totales"], meta["duracion_s"])
          == (ENGINE, FPS, FRAMES, FRAMES / FPS), "Motor o tiempos de Physika inesperados")
    path = DATA_DIR / "trayectorias_physika_30s.npz"
    check(digest(path) == meta["sha256_npz"], "El archivo de Physika difiere de su ficha")
    shapes = {"a1_out": (144, 32, 3), "a1_in": (144, 18, 3), "a1_shell_r": (1,),
              "a2_sats": (156, 4, 3), "a2_sats_q": (156, 4, 4), "a2_wf": (156, 16, 3),
              "a2_earth_r": (1,), "a3_quat": (144, 28, 4), "a4_echo": (144, 8, 3),
              "a4_gr": (144, 8, 3), "a5_nodes": (132, 21, 3)}
    with np.load(path, allow_pickle=False) as archive:
        data = {k: archive[k] for k in shapes}
    for key, shape in shapes.items():
        check(data[key].shape == shape and np.isfinite(data[key]).all(), f"Serie inválida {key}")
    ctrl = meta["controles_fisicos_maqueta"]
    radii = np.linalg.norm(data["a1_in"], axis=-1)
    minimum = float(radii.min())
    bounced = int(np.sum((radii.min(0) < radii[0]) & (radii.min(0) < radii[-1])))
    exterior = int(np.sum(np.linalg.norm(data["a1_out"][-1], axis=-1) > data["a1_shell_r"][0]))
    dx = float(np.abs(np.diff(data["a4_gr"][-2:, :, 0], axis=0)).max())
    check(minimum == ctrl["act1_radio_min_exterior_m"] and round(minimum, 4) == 2.2958
          and bounced == 18 and ctrl["act1_sondas_exteriores_rebotadas"] == "18/18"
          and dx == ctrl["act4_max_dx_final_absorcion_gr_m"] == 0, "Control cinemático fallido")

    pilot = read_json("CALIBRACION_PILOTO_GW150914.json")
    profile = np.asarray(pilot["profile_real"], dtype=np.float64)
    real = pilot["real"]
    check(pilot["evento"] == "GW150914-v3" and profile.shape == (111, 2)
          and np.array_equal(profile[:, 0], np.arange(60, 501, 4))
          and np.all((profile[:, 1] >= 0) & (profile[:, 1] <= 10.8)), "Perfil 5B inesperado")
    peak = profile[profile[:, 1].argmax()]
    check(peak[0] == real["lambda_best"] == 164 and peak[1] == real["rho_net_max"]
          and round(peak[1], 2) == 3.63 and real["clase"] == "RINGDOWN_GR_SIN_ECO",
          "Máximo real incoherente")
    injections = tuple((row["lambda_true"], row["resultado"]["lambda_best"],
                        row["resultado"]["rho_net_max"]) for row in pilot["calibraciones_eco"])
    check([x["target_rho1"] for x in pilot["calibraciones_eco"]] == [5., 7.]
          and [(t, b, round(r, 3)) for t, b, r in injections] == [(160, 148, 7.367), (240, 240, 9.383)]
          and all(x["resultado"]["clase"] == "ECO_COHERENTE_CANDIDATO"
                  for x in pilot["calibraciones_eco"]), "Calibraciones 5B incoherentes")

    summary = read_json("SINTESIS_CUANTITATIVA_V3.json")
    with (DATA_DIR / "MATRIZ_HIPOTESIS_V3.csv").open(encoding="utf-8-sig", newline="") as fh:
        rows = list(csv.DictReader(fh))
    groups = {"CUMPLE": "CUMPLE", "FALLA": "FALLA", "INDETERMINADO": "INDET",
              "INCONCLUSO": "INDET", "NO": "INDET", "REVISAR": "REV/CORR", "CORREGIDO": "REV/CORR"}
    counts = Counter(groups[r["veredicto"].split("_")[0]] for r in rows)
    check(len(rows) == summary["n_pruebas_matriz"] == 42
          and counts == {"CUMPLE": 24, "FALLA": 12, "INDET": 4, "REV/CORR": 2}
          and summary["total_entradas_abiertas"] == 202 and summary["total_teoremas_lean_437"] == 168
          and summary["dictamen_global"] == "NO_EVIDENCIA_DE_AGUJERO_BLANCO_INDETERMINADO",
          "Revisar recuento y dictamen")
    figures = {"corte_triple_candidatos": 0, "corte_triple_evaluados": 127,
               "corte_triple_sincronia_tau": "70/70", "nivel4_grb_cortos_vs_largos_p": 3.76e-12,
               "nivel5_bbh_hawking_ok": "339/339", "nivel5_rho_s_chi_eta": 0.2246,
               "ecos_gw_01_reales_cand": "0/16 (8 GR, 8 indet.)", "ecos_gw_01_inyecciones": "8/8",
               "ecos_gw_02_p_stack_real": 0.015, "ecos_gw_02_gw190521_l1_pct": 46.3}
    check(all(summary["cifras_clave"][k] == v for k, v in figures.items()), "Cifras V3 inesperadas")
    evidence = "\n".join(r["evidencia_resumen"] for r in rows)
    for key in ("-42.1143 deg (flag 2)", "+4.2684 s", "49/55 > 1e3 s", "5/8 fuertes",
                "prompt FRED ordinario", "1 alerta L1 GW190521 (Lam=1580)", "0 candidatos confirmados"):
        check(key in evidence, f"Dato ausente en la matriz {key}")
    data["crown"] = crown_positions(data["a5_nodes"])
    return Sources(data, profile, real, injections, {
        "npz_sha256": meta["sha256_npz"], "r_min_m": minimum, "rebotes": bounced,
        "sondas_salientes": data["a1_out"].shape[1], "salientes_fuera_al_final": exterior,
        "max_dx_final_gr_m": dx, "profile_real": len(profile), "real": list(map(float, peak)),
        "calibraciones_true_best_rho": injections, "hipotesis": dict(counts),
        "bloques_lean_literales": [a.file for a in ACTS],
    })


# Tipografía. El glifo de un punto Unicode sin asignar sirve de testigo del
# rectángulo .notdef de cada fuente. Sólo se admite tinta real y distinta.
FACES = {"mono": "consola", "bold": "consolab", "symbol": "seguisym",
         "sans": "segoeui", "semi": "seguisb", "heavy": "segoeuib",
         "title": "cambriab", "serif": "cambria", "italic": "georgiai"}


@lru_cache(100)
def font(face, size):
    path = Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts" / (FACES[face] + ".ttf")
    return ImageFont.truetype(str(path), size, layout_engine=ImageFont.Layout.BASIC)


@lru_cache(512)
def signature(face, size, ch):
    mask = font(face, size).getmask(ch, mode="L")
    return mask.size, bytes(mask)


@lru_cache(1024)
def supports(face, size, ch):
    sig = signature(face, size, ch)
    return any(sig[1]) and sig != signature(face, size, "\u0378") and sig != signature(face, size, "\uffff")


@lru_cache(256)
def lean_face(ch):
    for face in ("mono", "symbol"):
        if ch == " " or supports(face, 20, ch):
            return face
    raise ValueError(f"Sin glifo U+{ord(ch):04X} en Consolas ni Segoe UI Symbol")


def audit_fonts():
    used = sorted({ch for a in ACTS for ch in a.theorem if not ch.isascii()})
    required = "".join(dict.fromkeys(GLYPHS + "".join(used)))
    missing = {FACES[f]: "".join(c for c in required if not supports(f, 20, c))
               for f in ("mono", "symbol")}
    fallback = "".join(c for c in required if lean_face(c) == "symbol")
    return {"inventario": required, "cantidad": len(required), "lean_no_ascii": "".join(used),
            "ausentes_por_fuente": missing, "suplidos_por_seguisym": fallback, "sin_glifo": 0}


@lru_cache(1400)
def stamp(face, size, text):
    """Máscara recortada a la tinta. El desplazamiento conserva la línea base."""
    for c in set(text):
        if not c.isascii():
            check(supports(face, size, c), f"Falta {c} en {face} a {size} px")
    mask, (dx, dy) = font(face, size).getmask2(text, mode="L", anchor="ls")
    ink = Image.frombytes("L", mask.size, bytes(mask))
    box = ink.getbbox()
    check(box is not None, f"Texto vacío {text!r}")
    return ink.crop(box), dx + box[0], dy + box[1]


def inside(box, region):
    return box[0] >= region[0] and box[1] >= region[1] and box[2] <= region[2] and box[3] <= region[3]


def overlaps(a, b):
    return a[0] < b[2] and b[0] < a[2] and a[1] < b[3] and b[1] < a[3]


def tint(color, factor):
    return tuple(min(255, max(0, round(c * factor))) for c in color)


def smooth(t):
    t = min(1., max(0., t))
    return t * t * (3 - 2 * t)


@lru_cache(32)
def glass(w, h, radius, fill, border):
    layer = Image.new("RGBA", (w, h))
    ImageDraw.Draw(layer).rounded_rectangle((0, 0, w - 1, h - 1), radius, fill, border, 1)
    return layer


@lru_cache(1)
def lean_glass():
    layer = glass(874, 358, 20, (10, 16, 28, 224), (97, 186, 177, 235)).copy()
    d = ImageDraw.Draw(layer)
    for i in range(4, 24):
        d.line((i, 19, i, 338), fill=(10 + int(26 * math.exp(-(i-4)/5)),
                                        16 + int(84 * math.exp(-(i-4)/5)),
                                        28 + int(74 * math.exp(-(i-4)/5)), 235))
    d.rounded_rectangle((0, 18, 3, 339), 2, (*LIGHT, 255))
    for y in (59, 298):
        d.line((26, y, 850, y), fill=(*LINE, 230))
    return layer


class Canvas:
    """Un mismo trazado para la verificación geométrica y el render a color."""
    def __init__(self, frame, paint):
        self.frame, self.paint = frame, paint
        self.labels = []
        self.ink_count = 0
        self.typed = 0
        self.curves = None
        if paint:
            self.image = background().copy()
            self.draw = ImageDraw.Draw(self.image, "RGBA")
            self.glow = Image.new("RGB", (W, H))
            self.emit = ImageDraw.Draw(self.glow)
            stars(self, frame / FPS)

    def register(self, box, text, region=SAFE):
        check(inside(box, SAFE) and inside(box, region),
              f"Cuadro {self.frame} fuera de zona {box} / {region} en {text!r}")
        for other, name in self.labels:
            if overlaps(box, other):
                raise ValueError(f"Cuadro {self.frame}, choque {text!r} {box} con {name!r} {other}")
        self.labels.append((box, text))

    def label(self, x, y, text, size, color=INK, face="semi", align="left", region=SAFE):
        mask = stamp(face, size, text)[0]
        w, h = mask.size
        left = round(x - {"left": 0, "center": w/2, "right": w}[align])
        top = round(y - h/2)
        box = (left, top, left+w, top+h)
        self.register(box, text, region)
        self.ink_count += 1
        if self.paint:
            self.image.paste(color, box, mask)
        return box

    def panel(self, rect, radius=18, fill=(7, 15, 26, 225), border=(72, 113, 126, 205)):
        check(inside(rect, SAFE), f"Panel fuera de zona {rect}")
        if self.paint:
            x, y, r, b = rect
            layer = glass(r-x, b-y, radius, fill, border)
            self.image.paste(layer, (x, y), layer)

    def start_curves(self, box):
        # Dibujar juntas las líneas finas a triple resolución evita escalones
        # en los arcos. Se amplía únicamente la zona de las curvas.
        self.curve_box = tuple(int(v) for v in box)
        region = self.image.crop(self.curve_box)
        self.curve_image = region.resize((3*region.width, 3*region.height), Image.Resampling.NEAREST)
        self.curves = ImageDraw.Draw(self.curve_image, "RGBA")

    def finish_curves(self):
        result = self.curve_image.reduce(3)
        self.image.paste(result, self.curve_box)
        self.curves = None
        del self.curve_image

    def bloom(self):
        if not self.paint:
            return
        # El desenfoque trabaja a 270 × 480. Sólo se recompone la zona luminosa.
        small = self.glow.resize((270, 480), BILINEAR)
        tight = small.filter(ImageFilter.GaussianBlur(2.7))
        wide = small.filter(ImageFilter.GaussianBlur(9.0))
        light = ImageChops.add(tight, wide, scale=1.25)
        crop = (0, 324, W, 1140)
        light = light.resize((W, 816), BILINEAR, box=(0, 81, 270, 285))
        self.image.paste(ImageChops.screen(self.image.crop(crop), light), crop)


# Cada fila guarda los contornos de sus caracteres. Así se puede escribir
# a cualquier velocidad sin cambiar de color una palabra a medio teclear.
@lru_cache(5)
def code_rows(act):
    source = act.theorem
    lines = source.replace("∧ 0 < Blanca.interiorLuz", "∧\n              0 < Blanca.interiorLuz").splitlines()
    check(" ".join(source.split()) == " ".join(" ".join(lines).split()), "Corte Lean incorrecto")
    rows = []
    for i, line in enumerate(lines):
        baseline = 1323 + round((i - (len(lines) - 1) / 2) * 39)
        x = CODE[0]
        chars = []
        for m in re.finditer(r"[\w.]+|[^\w.]", line):
            token = m.group()
            color = INK
            if token in ("theorem", "∀", "∃", "¬", "∧", "↔", "≤", "≠", "∈", "∑", "→"):
                color = LIGHT
            elif token in ("ℝ", "ℕ", "Type", "Prop", "Bool", "Finset.range") or token.startswith("Blanca."):
                color = AMBER
            elif token in "{}(),:=":
                color = STEEL
            elif m.start() == 8 and i == 0:
                color = PEACH
            elif token in ("0", "1", "2"):
                color = (158, 198, 255)
            for ch in token:
                face = lean_face(ch)
                advance = round(font(face, 20).getlength(ch))
                box, mask = None, None
                if ch != " ":
                    mask, dx, dy = stamp(face, 20, ch)
                    box = (x+dx, baseline+dy, x+dx+mask.width, baseline+dy+mask.height)
                    check(inside(box, CODE), f"Desborde Lean {act.file} {ch} {box}")
                x += advance
                chars.append((box, mask, color, x))
        check(len(chars) == len(line) and x+6 <= CODE[2], f"Línea demasiado larga en {act.file}")
        rows.append((baseline, line, chars))
    return rows


def lean_card(c, act, local):
    if c.paint:
        layer = lean_glass()
        c.image.paste(layer, CARD[:2], layer)
        c.draw.ellipse((788, 1462, 796, 1470), fill=LIGHT)
    lean_hdr = ("LEAN 4 · EXTRACTO · PRIMER CONJUNTIVO"
                if act.file == "CorteTriple.lean" else "LEAN 4 · TEOREMA CONDICIONAL")
    c.label(82, 1168, lean_hdr, 21, LIGHT, "heavy", region=CARD)
    c.label(906, 1168, act.file, 20, DUST, "mono", "right", CARD)
    c.label(82, 1466, "v4.37.0-rc1 · #print axioms", 20, DUST, "mono", region=CARD)
    c.label(906, 1466, "0 sorryAx", 20, LIGHT, "bold", "right", CARD)
    rows = code_rows(act)
    count = sum(len(line) for _, line, _ in rows)
    progress = min(1, max(0, (local - 2) / (0.58 * (act.stop - act.start))))
    left = c.typed = round(progress * count)
    for baseline, line, chars in rows:
        n = min(left, len(chars))
        cursor = chars[n-1][3] if n else CODE[0]
        if n:
            c.register((CODE[0], baseline-21, cursor, baseline+7), line[:n], CODE)
            for box, mask, color, _ in chars[:n]:
                if box:
                    check(inside(box, CODE), f"Carácter Lean recortado {box}")
                    c.ink_count += 1
                    if c.paint:
                        c.image.paste(color, box, mask)
        left -= n
        if left == 0:
            caret = (cursor+3, baseline-16, cursor+6, baseline+4)
            check(inside(caret, CODE), "Cursor fuera de la tarjeta")
            if c.paint and (local // 9) % 2 == 0:
                c.draw.rectangle(caret, fill=LIGHT)
            break
    if c.frame in SAMPLES[1::2]:
        check(c.typed == count, "El teorema no está completo en la segunda muestra")


def overlay(c, act, local):
    rail = (56, 220, 930, 244)
    c.label(56, 232, act.tag, 22, LIGHT, "bold", region=rail)
    clock = f"{c.frame / FPS:04.1f} / 30.0 s".replace(".", ",")
    c.label(930, 232, clock, 22, DUST, "mono", "right", rail)
    if c.paint:
        c.draw.line((56, 248, 930, 248), fill=LINE, width=2)
        x = 56 + round(874 * (c.frame+1) / FRAMES)
        c.draw.line((56, 248, x, 248), fill=LIGHT, width=2)
        for a in ACTS[1:]:
            xx = 56 + round(874 * a.start / FRAMES)
            c.draw.line((xx, 247, xx, 250), fill=BG, width=3)
    for i, line in enumerate(act.headline):
        c.label(56, 281 + 51*i, line, 50, INK if i == 0 else PEACH, "title",
                region=(56, 256, 930, 357))
    lean_card(c, act, local)
    if c.paint:
        c.draw.line((56, 1513, 930, 1513), fill=LINE)
    status = (56, 1506, 930, 1550)
    c.label(56, 1535, "Analogía mecánica ilustrativa · " + ENGINE, 22, DUST, region=status)
    c.label(930, 1535, act.credit, 20, LIGHT, "semi", "right", status)


# Fondo determinista de polvo interestelar. Las octavas son campos de ruido
# a escalas distintas, como varias capas de nubes vistas a contraluz.
def cloud_noise(rng, w, h, sizes):
    field = np.zeros((h, w), np.float32)
    for i, n in enumerate(sizes):
        grid = rng.standard_normal((max(2, round(n*h/w)), n), dtype=np.float32)
        field += np.asarray(Image.fromarray(grid).resize((w, h), Image.Resampling.BICUBIC)) * (0.62**i)
    return field


@lru_cache(1)
def background():
    rng = np.random.default_rng(71204)
    w, h = W//2, H//2
    y, x = np.mgrid[:h, :w].astype(np.float32) * 2
    u, v = (x-CX)/510, (y-717)/340
    noise = cloud_noise(rng, w, h, (6, 13, 28, 58, 124, 245, 490))
    drift = cloud_noise(rng, w, h, (4, 10, 21, 42, 90))
    lane = v + 0.54*u + 0.17*np.sin(5*u) + 0.14*drift
    gas = np.exp(-lane**2*1.5) * (0.55 + 0.45*np.clip(noise + 0.7, 0, 2.6))
    base = np.exp(-0.85*(u*u+v*v))
    veil = 0.4*np.exp(-((v-2.68+0.35*u)**2)*2)
    blue = (0.55 + 0.45*np.tanh(2.5*u+0.42*noise)) * gas
    red = (gas - blue) * 0.84
    rgb = np.zeros((h, w, 3), dtype=np.float32) + np.array(BG, np.float32)
    for channel, color in ((base, (5, 13, 23)), (blue, (8, 35, 44)), (red, (37, 21, 13)),
                           (veil*(1+0.26*noise), (6, 17, 26))):
        rgb += channel[..., None] * np.array(color, np.float32)
    rgb += rng.normal(0, 0.74, (h, w, 1)).astype(np.float32)
    im = Image.fromarray(np.clip(rgb, 0, 255).astype("uint8")).resize((W, H), BILINEAR)
    d = ImageDraw.Draw(im, "RGBA")
    # Pocos arcos fuera de la zona útil enmarcan la columna sin ocupar la interfaz.
    for radius, alpha in ((922, 38), (941, 19), (960, 12), (1008, 24)):
        d.ellipse((CX-radius, 890-radius*.82, CX+radius, 890+radius*.82), outline=(*STEEL, alpha))
    for x0, y0, k, a in zip(rng.integers(0, W, 2400), rng.integers(0, H, 2400),
                            rng.integers(0, 3, 2400), rng.integers(14, 96, 2400)):
        d.point((int(x0), int(y0)), fill=(*(ICE, PEACH, DUST)[k], int(a)))
    return im


@lru_cache(1)
def star_catalog():
    rng = np.random.default_rng(137)
    return [(rng.uniform(0, W), rng.uniform(0, H), rng.uniform(.14, 1.)**2,
             (ICE, PEACH, DUST)[i % 3]) for i in range(460)]


def stars(c, seconds):
    d = c.draw
    for x0, y0, r, color in star_catalog():
        x = round((x0 - seconds*(.65+3.5*r)) % W)
        y = round((y0 + seconds*r*.75) % H)
        a = int((50+151*r) * (.8+.2*math.sin(1.6*seconds + y0)))
        if r < .6:
            d.point((x, y), fill=(*color, a))
        else:
            d.ellipse((x-1, y-1, x+1, y+1), fill=(*color, a))
            if r > .96:
                d.line((x-5, y, x+5, y), fill=(*color, a//3))
                d.line((x, y-5, x, y+5), fill=(*color, a//3))


@lru_cache(96)
def halo_sprite(r, color):
    y, x = np.ogrid[-r:r+1, -r:r+1]
    q = ((y*y + x*x) / r**2).astype(np.float32)
    intensity = .82*np.exp(-16*q) + .18*np.exp(-4*q)
    return Image.fromarray((intensity[..., None] * np.float32(color)).astype("uint8"))


def screen(c, sprite, x, y):
    x0, y0 = round(x) - sprite.width//2, round(y) - sprite.height//2
    box = (x0, y0, x0 + sprite.width, y0 + sprite.height)
    c.image.paste(ImageChops.screen(c.image.crop(box), sprite), box)


def halo(c, x, y, r, color):
    screen(c, halo_sprite(r, color), x, y)


def dot(c, x, y, radius, color, shine=True):
    x, y = round(x), round(y)
    if shine:
        halo(c, x, y, 5*radius, tint(color, .54))
        c.emit.ellipse((x-radius-2, y-radius-2, x+radius+2, y+radius+2), fill=color)
    c.draw.ellipse((x-radius, y-radius, x+radius, y+radius), fill=color)
    r = max(1, int(radius*.48))
    c.draw.ellipse((x-r, y-r, x+r, y+r), fill=(255, 253, 239))


def poly(c, pts, color, width=1, glow=0, alpha=255):
    if len(pts) < 2:
        return
    points = np.asarray(pts, np.float32)[:, :2]
    if c.curves is None:
        c.draw.line(points.ravel().tolist(), fill=(*color, alpha), width=width, joint="curve")
    else:
        enlarged = (points-c.curve_box[:2])*3+1
        c.curves.line(enlarged.ravel().tolist(), fill=(*color, alpha), width=3*width, joint="curve")
    if glow:
        c.emit.line(points.ravel().tolist(), fill=tint(color, alpha/255), width=glow)


@lru_cache(24)
def angles(n):
    a = np.linspace(0, TAU, n+1)
    return np.cos(a), np.sin(a)


def oval(x, y, rx, ry, tilt=0., n=160):
    co, si = angles(n)
    a, b = math.cos(tilt), math.sin(tilt)
    return np.column_stack((x+rx*co*a-ry*si*b, y+rx*co*b+ry*si*a))


def project(points, yaw, pitch, distance=24.):
    """Cámara de perspectiva. Las dos primeras coordenadas forman la pantalla."""
    co, si = math.cos(yaw), math.sin(yaw)
    a, b = math.cos(pitch), math.sin(pitch)
    x, y, z = np.moveaxis(points, -1, 0)
    u, d = x*co-z*si, z*co+x*si
    v, depth = y*a+d*b, d*a-y*b
    factor = distance/(distance-depth)
    return np.stack((u*factor, -v*factor, depth), axis=-1)


def quaternion_rotate(v, q):
    # Jolt almacena cada giro como (x, y, z, w), con w al final.
    axis = q[..., :3]
    return v + 2*np.cross(axis, np.cross(axis, v)+q[..., 3:]*v)


def contained(pts, area, title):
    xy = np.asarray(pts).reshape(-1, 2)
    check(np.isfinite(xy).all() and inside((*xy.min(0), *xy.max(0)), area),
          f"{title} fuera de {area}, extremos {xy.min(0)} {xy.max(0)}")


def trail(c, history, color, width=3, alpha=225):
    if len(history) < 2:
        return
    k = min(len(history)-1, 6)
    for j in range(k):
        first, last = j*(len(history)-1)//k, (j+1)*(len(history)-1)//k
        f = (j+1)/k
        poly(c, history[first:last+1], color, max(1, round(width*f)), 1+round(4*f), int(alpha*f**1.5))


def metric(c, text, width, color=LIGHT):
    box = (CX-width//2, 1057, CX+width//2, 1111)
    c.panel(box, 26, (9, 26, 34, 225), (74, 138, 139, 215))
    c.label(CX, 1084, text, 27, color, "semi", "center", box)


# I · Las posiciones y la historia son de Physika. El resplandor, la cámara
# y las superficies luminosas son recursos ópticos para ilustrar la maqueta.
@lru_cache(1)
def shell_light():
    y, x = np.mgrid[-300:301, -300:301].astype(np.float32) / 200
    r, az = np.hypot(x, y), np.arctan2(y, x)
    noise = cloud_noise(np.random.default_rng(851), 601, 601, (18, 37, 70, 174, 408))
    streak = .5 + .28*np.cos(az*137 + r*2) + .2*np.cos(az*281 - r*9)
    edge = np.exp(-18*np.abs(r-1)) * (1.25 + .25*noise + streak*.5)
    wall = np.exp(-3.5*np.abs(1-r)) * (r < 1) * (.72 + .13*noise)
    light = np.exp(-5*r) * (1.25 + .3*noise + streak)
    rays = np.exp(-39*np.abs(y+.18*x)) * np.exp(-2.4*r)
    rgb = (edge[..., None]*np.float32([87, 163, 159])
           + wall[..., None]*np.float32([11, 74, 102])
           + light[..., None]*np.float32([227, 245, 211])
           + rays[..., None]*np.float32([190, 232, 212]))
    rgb *= np.clip((1.5-r)*3, 0, 1)[..., None]
    return Image.fromarray(np.clip(rgb, 0, 255).astype("uint8"))


def shell(c, radius, yaw, pitch, t):
    x, y = CX, 701
    size = 2*round(1.5*radius)+1
    screen(c, shell_light().resize((size, size), BILINEAR), x, y)
    rw, rh = math.ceil(2.05*radius)+4, math.ceil(1.08*radius)+4
    c.start_curves((x-rw, y-rh, x+rw, y+rh))
    co, si = angles(120)
    for j in range(9):
        a = j*math.pi/9 + .24*t
        points = np.column_stack((co*math.cos(a), si, co*math.sin(a)))
        curve = project(points, yaw, pitch, 18)
        poly(c, curve[:, :2]*radius + (x, y), LIGHT, 1, alpha=68)
    for j in range(-4, 5):
        b = math.sin(.295*j)
        r = math.sqrt(1-b*b)
        points = np.column_stack((r*co, np.full_like(co, b), r*si))
        curve = project(points, yaw, pitch, 18)
        poly(c, curve[:, :2]*radius + (x, y), ICE, alpha=76)
    for k, strength in ((.96, 94), (1, 246), (1.06, 120)):
        poly(c, oval(x, y, radius*k, radius*k), ICE, 2 if k == 1 else 1, 3, strength)
    tilt = -.22 + .08*math.sin(t*4)
    for j in range(18):
        r = radius*(1.05+j*.051)
        curve = oval(x, y, r, r*(.23+.03*math.cos(t*5+j*.17)), tilt, 240)
        lo = int(240*(t*.43 + .078*j)) % 240
        path = np.roll(curve, lo, axis=0)
        poly(c, path[:95+j*6], LIGHT if j % 3 else PEACH, 1, 2 if j % 4 == 0 else 0,
             160-j*6)
    c.finish_curves()
    halo(c, x, y, 88, (122, 229, 221))
    for rr, a in ((.20, 44), (.14, 110), (.10, 229)):
        poly(c, oval(x, y, radius*rr+4, radius*rr+4), INK, 2, 4, a)
    dot(c, x, y, max(7, round(radius*.09)), ICE)


def act_one(c, src, f, t):
    d = src.tracks
    yaw, pitch = .35+t*1.287, .31+.09*math.sin(t*math.pi)
    hist = slice(max(0, f-28), f+1)
    probes = np.concatenate((d["a1_out"][hist], d["a1_in"][hist]), axis=1)
    view = project(probes, yaw, pitch, 34)
    half = np.abs(view[..., :2]).max(axis=(0, 1))
    zoom = min(390/half[0], 275/half[1], 82.)
    xy = view[..., :2]*zoom + (CX, 701)
    contained(xy, (96, 424, 890, 979), "Sondas I")
    radius = float(d["a1_shell_r"][0])*zoom
    if c.paint:
        halo(c, CX, 701, 430, (8, 45, 52))
        c.start_curves((64, 394, 922, 1005))
        for k in range(3):
            poly(c, oval(CX, 701, 394+k*14, 229+k*16, -.27), STEEL, alpha=72-15*k)
        for k in range(100):
            a = TAU*k/100
            v = np.array((math.cos(a), math.sin(a)))
            seg = np.array([v*282, v*(294 if k % 5 == 0 else 286)]) + (CX, 701)
            poly(c, seg, DUST, alpha=97 if k % 5 == 0 else 46)
        c.finish_curves()
        order = np.argsort(view[-1, :, 2])
        for front in (False, True):
            if front:
                shell(c, radius, yaw, pitch, t)
            for i in order:
                z = view[-1, i, 2]
                if (z >= 0) != front:
                    continue
                color = LIGHT if i < 32 else AMBER
                x, y = xy[-1, i]
                tail = xy[:, i]
                if i < 32:
                    poly(c, [(CX, 701), (x, y)], LIGHT, alpha=32)
                trail(c, tail, TEAL if i < 32 else ORANGE, 4, 235 if front else 162)
                dot(c, x, y, 6 if front else 4, color if front else tint(color, .83))
        for x, side in ((86, 1), (900, -1)):
            poly(c, [(x, 410), (x+side*92, 410), (x+side*116, 434)], STEEL, alpha=165)
    c.bloom()
    c.label(86, 388, "θ₊ > 0, θ₋ > 0", 27, LIGHT, "bold")
    c.label(900, 388, "r = 2m", 27, AMBER, "bold", "right")
    c.label(CX, 1022, "Vaidya saliente: luz escapa · aviso exterior no entra", 30, INK, "semi", "center")
    metric(c, f"32 salientes · 18/18 rebotan (r_min {decimal(src.summary['r_min_m'])} m)", 650)


# II · La esfera es una textura de síntesis, sin cartografía externa. La
# iluminación viene de la izquierda y el cono queda detrás de la Tierra.
@lru_cache(2)
def planet(radius):
    r = radius * 2
    n = 2*r+1
    y, x = np.mgrid[-r:r+1, -r:r+1].astype(np.float32) / r
    mask = x*x+y*y <= 1
    z = np.sqrt(np.maximum(0, 1-x*x-y*y))
    sunlight = np.clip(-.90*x - .34*y + .27*z, 0, 1)
    rng = np.random.default_rng(1701)
    continents = cloud_noise(rng, n, n, (5, 9, 18, 36, 72, 140, 260))
    clouds = cloud_noise(rng, n, n, (7, 17, 45, 104, 225, 350))
    ocean = np.float32((19, 88, 152))
    land = np.float32((66, 140, 122))
    land_mask = np.clip((continents-.65)*6, 0, 1)
    rgb = ocean + land_mask[..., None]*(land-ocean)
    haze = np.clip((clouds + .5*np.sin(22*y+3*continents)-.37)*.57, 0, .94)
    rgb += (np.float32((227, 240, 248))-rgb)*haze[..., None]
    rgb *= (.07+1.1*sunlight**.72)[..., None]
    rgb += np.float32([4, 8, 21])
    night = (sunlight < .025) & (continents > .66) & (rng.random((n, n)) < .055)
    rgb[night] += np.float32([170, 97, 41])
    limb = (1-z)**3*(.4+sunlight*1.6)
    rgb += limb[..., None]*np.float32([90, 194, 239])
    rgba = np.dstack((np.clip(rgb, 0, 255).astype("uint8"), np.uint8(mask)*255))
    return Image.fromarray(rgba).resize((2*radius+1, 2*radius+1), Image.Resampling.LANCZOS)


def satellite(c, x, y, tilt, color):
    co, si = math.cos(tilt), math.sin(tilt)
    def at(u, v):
        return (x+co*u-si*v, y+si*u+co*v)
    d = c.draw
    halo(c, x, y, 64, tint(color, .45))
    for s in (-1, 1):
        corners = [at(s*u, v) for u, v in ((10, -7), (32, -7), (32, 7), (10, 7))]
        d.polygon(corners, fill=(17, 43, 65), outline=color)
        for u in (17, 24):
            d.line((at(s*u, -7), at(s*u, 7)), fill=(*color, 140))
        d.line((at(s*10, 0), at(s*32, 0)), fill=(*color, 154))
    d.polygon([at(-9, -10), at(9, -10), at(9, 10), at(-9, 10)], fill=(37, 52, 60), outline=INK)
    dot(c, x, y, 5, color)


WAVE_WINDOWS = ((654, 395, 922, 450), (143, 478, 343, 529),
                (656, 825, 928, 946), (64, 900, 449, 984))


@lru_cache(1)
def wave_mask():
    # Una máscara opaca bajo los rótulos se difumina sólo por fuera.
    layer = Image.new("L", (874, 596))
    mask = ImageDraw.Draw(layer)
    for x, y, r, b in WAVE_WINDOWS:
        mask.rectangle((x-56, y-395, r-56, b-395), fill=255)
    return ImageChops.lighter(layer, layer.filter(ImageFilter.GaussianBlur(11)))


def wave(c, data, f, yaw):
    # Una familia de crestas paralelas repite la fase del frente incidente.
    # Los dieciséis puntos y sus desviaciones sí proceden de a2_wf.
    area = (56, 395, 930, 991)
    before = c.image.crop(area)
    wave_history = data[max(0, f-10):f+1]
    pts = project(wave_history, yaw, .46, 24)[..., :2]*108 + (574, 705)
    u = (float(data[f, 0, 0])*108*math.cos(yaw)+574)
    for j in range(-7, 6):
        x = u + j*205
        if x < 4 or x > 630:
            continue
        for k in range(3):
            line = np.array([[x-45+4*k, 458], [x+48+4*k, 948]])
            if line[:, 0].min() < 58:
                continue
            poly(c, line, AMBER, 1 if k else 2, 3 if k == 0 else 0, (81, 39, 20)[k])
    # La ventana se cierra suavemente cuando el frente sale del encuadre.
    for i in range(pts.shape[1]):
        x, y = pts[-1, i]
        if 72 < x < 914 and 428 < y < 968:
            hist = pts[:, i]
            hist = hist[(hist[:, 0] >= 64) & (hist[:, 0] < 922) & (hist[:, 1] > 416) & (hist[:, 1] < 980)]
            trail(c, hist, AMBER, 3)
            dot(c, x, y, 4, AMBER)
    c.image.paste(before, area, wave_mask())
    c.glow.paste((0, 0, 0), area, wave_mask())


def act_two(c, src, f, t):
    d = src.tracks
    yaw = .42+.124*t
    pos = d["a2_sats"][f]
    view = project(pos, yaw, .46, 24)
    xy = view[:, :2]*108 + (574, 705)
    contained(xy, (92, 425, 894, 891), "Satélites II")
    ex, ey = 574, 705
    r = round(float(d["a2_earth_r"][0])*108)
    check(np.linalg.norm(xy-(ex, ey), axis=1).min() > r+33, "Satélite sobre el disco terrestre")
    shadow = ((ex, ey-r), (916, ey-61), (916, ey+61), (ex, ey+r))
    check(ex < xy[2, 0] < 916 and abs(xy[2, 1]-ey) < 60, "Suzaku fuera del cono")
    if c.paint:
        halo(c, ex, ey, 326, (19, 64, 99))
        for i in range(3):
            poly(c, oval(ex, ey, 259+i*15, 132+i*7, -.59), STEEL, alpha=92-25*i)
        wave(c, d["a2_wf"], f, yaw)
        c.draw.polygon(shadow, fill=(7, 8, 20, 225))
        c.emit.polygon(shadow, fill=(0, 0, 0))
        c.emit.ellipse((ex-r, ey-r, ex+r, ey+r), fill=(0, 0, 0))
        for i in (0, 2):
            poly(c, shadow[i:i+2], ROSE, 2, 2, 153)
        for j in range(7):
            k = (j-3)/4
            poly(c, [(ex, ey+k*r), (916, ey+k*61)], ROSE, alpha=28)
        poly(c, oval(ex, ey, r+3, r+3), (126, 206, 254), 3, 9, 150)
        earth = planet(r)
        c.image.paste(earth, (ex-r, ey-r), earth)
        # Cada etiqueta tiene un sitio fijo aun cuando se mueve el satélite.
        axes = quaternion_rotate(np.tile([1., 0., 0.], (4, 1)), d["a2_sats_q"][f])
        vectors = project(pos+axes, yaw, .46, 24)[:, :2] - view[:, :2]
        leaders = [((695, 452), (876, 452)), ((380, 535), (164, 535)),
                   ((815, 821), (914, 821)), ((222, 894), (354, 894))]
        colors = (LIGHT, LIGHT, ROSE, AMBER)
        for i in np.argsort(view[:, 2]):
            x, y = xy[i]
            poly(c, [(x, y), *leaders[i]], colors[i], 2, alpha=184)
            satellite(c, x, y, math.atan2(vectors[i, 1], vectors[i, 0]), colors[i])
    c.bloom()
    labels = [
        c.label(876, 422, "Fermi/GBM", 30, LIGHT, "heavy", "right"),
        c.label(164, 505, "Swift/BAT", 30, LIGHT, "heavy"),
        c.label(914, 849, "Suzaku/WAM", 30, ROSE, "heavy", "right"),
        c.label(914, 886, "GRB 060614 · oculto", 25, INK, "semi", "right"),
        c.label(914, 922, "−42,11° · flag 2", 25, PEACH, "mono", "right"),
        c.label(80, 923, "Konus-Wind", 30, AMBER, "heavy"),
        c.label(80, 962, "Wind–Swift · demora +4,27 s", 25, INK),
    ]
    for rect in labels:
        check(any(inside(rect, zone) for zone in WAVE_WINDOWS),
              f"Rótulo sin protección ante el frente de onda {rect}")
    for x, y in xy:
        check(all(not overlaps((x-34, y-22, x+34, y+22), box) for box in labels),
              "Satélite sobre una anotación")
    c.label(CX, 1023, "Órbita ilustrativa · python-atFunctions (ISAS/JAXA)", 28, INK, "semi", "center")
    metric(c, "0/127 sostenidos · 70/70 favorecen demora geométrica", 800)


# III · Dos poblaciones distintas. Sólo el gráfico inferior es esquemático.
@lru_cache(1)
def rotor_vectors():
    j = np.arange(28) % 14
    angle = TAU*((3*j) % 7)/7 + .31*(j//7)
    r = np.where(j < 7, .72, 1.)
    return np.column_stack((r*np.cos(angle), np.zeros(28), r*np.sin(angle)))


def rotors(c, q, f, t):
    lock = smooth((t-.08)/.79)
    sep, rad = 193*(1-lock), 157+84*lock
    centers = CX + np.repeat((-sep, sep), 14)
    # La inclinación evita proyectar de canto los dos discos al fusionarse.
    spin = quaternion_rotate(rotor_vectors(), q[max(f-13, 0):f+1])
    p = project(spin, 0, .66-.10*lock, 12)
    xy = p[..., :2]*rad + np.column_stack((centers, np.full(28, 542)))
    contained(xy, (70, 403, 915, 681), "Rotores III")
    if not c.paint:
        return
    for sign, color in ((-1, AMBER), (1, LIGHT)):
        x = CX + sign*sep
        y = 542
        tilt = sign*(.13 + .10*lock)
        halo(c, x, y, 256, tint(color, .27))
        c.start_curves((x-rad*1.23, y-rad*.60, x+rad*1.23, y+rad*.60))
        for j in range(16):
            rr = (1.20-j*.055)*rad
            orbit = oval(x, y, rr, rr*.416, tilt, 160)
            poly(c, orbit, color, alpha=46 if j % 4 else 86)
            a = int(j*23 + sign*200*t)
            arc = np.roll(orbit, a, axis=0)[:18+3*j]
            poly(c, arc, color, 2, 3, 156 if j % 4 == 0 else 80)
        c.finish_curves()
        # Creciente iluminado alrededor del centro de cada rotor.
        core = 32+lock*16
        c.draw.ellipse((x-core, y-core, x+core, y+core), fill=(4, 8, 14, 235))
        poly(c, oval(x, y, core, core), color, 3, 8, 229)
        route = oval(x, y, rad*.87, rad*.30, tilt)
        poly(c, route[:81], color, 3, 6, 210)
    for i in np.argsort(p[-1, :, 2]):
        color = AMBER if i < 14 else LIGHT
        trail(c, xy[:, i], color, 3)
        dot(c, *xy[-1, i], 6 if p[-1, i, 2] > 0 else 4, color)


def xrt(c, f):
    box = (68, 806, 918, 1105)
    c.panel(box, 20, (9, 19, 30, 238), (72, 121, 131, 211))
    if c.paint:
        d = c.draw
        for x in range(97, 889, 99):
            d.line((x, 870, x, 1034), fill=(*STEEL, 35))
        for y in (870, 911, 952, 993, 1034):
            d.line((97, y, 889, y), fill=(*STEEL, 38))
        d.line((97, 870, 97, 1034, 889, 1034), fill=(*STEEL, 132), width=2)
        u = np.linspace(0, 1, 180)
        curve = np.column_stack((99 + 788*u, 1028-144*np.exp(-4.5*u)))
        d.polygon([*map(tuple, curve), (887, 1034), (99, 1034)], fill=(*TEAL, 31))
        c.start_curves((94, 874, 896, 1034))
        poly(c, curve, LIGHT, 2, alpha=118)
        visible = 2+round(178*(1-(1-min(f/94, 1))**2))
        poly(c, curve[:visible], LIGHT, 4, 7)
        c.finish_curves()
        dot(c, *curve[visible-1], 6, LIGHT)
        # El trazo discontinuo identifica la palabra "esquemática".
        left = CX-stamp("semi", 24, XRT_TITLE)[0].width//2
        x0 = left+round(font("semi", 24).getlength("Tendencia "))
        for x in range(x0, x0+round(font("semi", 24).getlength("esquemática")), 10):
            d.line((x, 856, x+5, 856), fill=AMBER, width=2)
    c.bloom()
    c.label(CX, 836, XRT_TITLE, 24, LIGHT, "semi", "center", box)
    c.label(884, 902, "49/55 ráfagas persisten > 10³ s", 32, INK, "heavy", "right", box)
    c.label(884, 951, "Cortos vs largos (>10⁴ s): p = 3,76×10⁻¹²", 26, PEACH, "semi", "right", box)
    c.label(CX, 1070, "GRB 140521A: no detección XRT (prompt FRED ordinario)",
            26, DUST, "semi", "center", box)


XRT_TITLE = "Tendencia esquemática Swift/XRT (UKSSDC) — población independiente"


def act_three(c, src, f, t):
    rotors(c, src.tracks["a3_quat"], f, t)
    xrt(c, f)
    c.label(CX, 389, "Analogía de rotores · Physika 0.2.0", 25, DUST, "semi", "center")
    box = (68, 684, 918, 786)
    c.panel(box, 18, (17, 21, 30, 239), (153, 117, 81, 210))
    c.label(CX, 712, "GWTC (LVK/GWOSC): 339/339 BBH · ρ < 1 y χ_crit ≥ 0,85",
            28, INK, "semi", "center", box)
    c.label(146, 757, "χ_eff–η_tilde (n=330) · ρ_s = +0,2246 < 0,25", 25, PEACH, "semi", region=box)
    c.panel((724, 739, 832, 775), 10, (64, 30, 35, 240), (196, 98, 94, 210))
    c.label(778, 757, "FALLA", 22, ROSE, "heavy", "center", box)


# IV · El panel mecánico tiene su propia escala. El panel de medidas nunca
# comparte coordenadas con la búsqueda 5C ni con la maqueta.
def cavity(c, src, f):
    curves = []
    for key, ox, oy, sx, bounds in (
        ("a4_echo", 271, 1.975, 65, (96, 418, 446, 612)),
        ("a4_gr", 876, -2.025, 137, (542, 418, 853, 612)),
    ):
        hist = src.tracks[key][:f+1]
        # La cámara mira las ocho calles de frente. El eje z separa los planos.
        x = ox + hist[..., 0]*sx + hist[..., 2]*12
        y = 515 - (hist[..., 1]-oy)*65 - hist[..., 2]*9
        xy = np.stack((x, y), axis=-1)
        contained(xy, bounds, key)
        curves.append(xy)
    if not c.paint:
        return
    c.draw.line((493, 378, 493, 694), fill=(*STEEL, 115), width=2)
    for left, right, col in ((101, 441, AMBER), (549, 883, LIGHT)):
        for y in curves[0][-1, :, 1]:
            poly(c, [(left, y), (right, y)], col, alpha=37)
    for wall, col, sign in ((98, AMBER, -1), (444, AMBER, 1), (879, LIGHT, 1)):
        halo(c, wall, 515, 136, tint(col, .14))
        poly(c, [(wall, 416), (wall, 614)], col, 4, 10)
        poly(c, [(wall+sign*11, 420), (wall+sign*11, 610)], col, 1, alpha=161)
        for y in range(421, 605, 12):
            poly(c, [(wall, y), (wall+sign*11, y+6)], col, 1, alpha=106)
    for j in range(6):
        x = 873-j*9
        c.draw.rectangle((x-9, 416, x, 614), fill=(*TEAL, 63-j*9))
    for i in range(8):
        path, absorbed = curves[0][:, i], curves[1][:, i]
        trail(c, path[-17:], ORANGE, 4)
        dot(c, *path[-1], 5, AMBER)
        # Queda una huella tenue de la distancia recorrida antes del reposo.
        poly(c, [absorbed[0], absorbed[-1]], TEAL, 2, alpha=142)
        trail(c, absorbed[-22:], LIGHT, 4)
        dot(c, *absorbed[-1], 5, LIGHT)


def pilot_plot(c, src):
    box = (72, 712, 918, 1105)
    c.panel(box, 19, (7, 15, 25, 242), (83, 126, 139, 221))
    left, top, right, bottom = 159, 773, 886, 960

    def px(lam):
        return left + (lam-60)*(right-left)/440

    def py(rho):
        return bottom - rho*(bottom-top)/10.8

    xy = np.column_stack((px(src.profile[:, 0]), py(src.profile[:, 1])))
    contained(xy, (left, top, right, bottom), "Perfil GW150914-v3")
    peak = src.real
    mx, my = px(peak["lambda_best"]), py(peak["rho_net_max"])
    marks = []
    if c.paint:
        for y in np.linspace(top, bottom, 5):
            poly(c, [(left, y), (right, y)], STEEL, alpha=54)
        for lam in (60, 160, 240, 320, 400, 500):
            poly(c, [(px(lam), top), (px(lam), bottom)], STEEL, alpha=44)
        poly(c, [(left, top), (left, bottom), (right, bottom)], STEEL, 2, alpha=171)
        ground = [(left, bottom), *map(tuple, xy), (right, bottom)]
        c.draw.polygon(ground, fill=(*TEAL, 42))
        c.start_curves((left-4, int(my)-5, right+4, bottom))
        poly(c, xy, LIGHT, 3, 4)
        c.finish_curves()
        dot(c, mx, my, 5, LIGHT)
        poly(c, [(mx+5, my-4), (mx+32, my-23), (408, my-23)], LIGHT, 2, alpha=200)
        poly(c, [(92, 1005), (898, 1005)], STEEL, alpha=100)
    for true, best, rho in src.injections:
        x, y = px(best), py(rho)
        check(inside((x-8, y-8, x+8, y+8), (left, top, right, bottom)), "Pico fuera del gráfico")
        color = AMBER if true != best else PEACH
        text = f"iny. Λ={true}" + (f" (pico {best})" if true != best else "") + f": ρ={decimal(rho)}"
        marks.append((x, y, color, text))
        if c.paint:
            if true != best:
                c.draw.line((px(true), y-9, px(true), y+9), fill=(*AMBER, 165), width=2)
            poly(c, [(x+11, y), (x+49, y)], color, 2, alpha=182)
            halo(c, x, y, 29, tint(color, .45))
            c.draw.polygon(((x, y-8), (x+8, y), (x, y+8), (x-8, y)), fill=color, outline=INK)
    c.bloom()
    c.label(94, 742, "Piloto 5B · GW150914-v3 (60–500 t_M)", 25, INK, "heavy", region=box)
    c.label(897, 742, peak["clase"], 20, LIGHT, "bold", "right", box)
    c.label(100, 865, "ρ", 23, DUST, "semi", "center", box)
    for value in (0, 10.8):
        c.label(144, py(value), decimal(value, 1 if value else 0), 20, DUST, "mono", "right", box)
    for value in (60, 160, 240, 320, 400, 500):
        c.label(px(value), 982, str(value), 20, DUST, "mono", "center", box)
    c.label(104, 982, "Λ", 22, DUST, "semi", "center", box)
    for x, y, color, text in marks:
        c.label(x+59, y, text, 23, color, "semi", region=box)
    c.label(421, my-23, f"ρ_max = {decimal(peak['rho_net_max'])}  ·  Λ = {peak['lambda_best']}",
            23, LIGHT, "semi", region=box)
    c.label(CX, 1035, "Búsqueda 5C (8,0 s) · 1 alerta L1 · GW190521_074359-v2",
            26, PEACH, "semi", "center", box)
    c.label(CX, 1076, "Λ=1580 · H1=0,356 · L1=6,378 · 46,3% bruto (88,12) · suav. (70,93): p_stack=0,015",
            20, DUST, "semi", "center", box)


def act_four(c, src, f, t):
    cavity(c, src, f)
    pilot_plot(c, src)
    for x, name, color, sub, result in (
        (271, "Cavidad  ·  γ > 0", AMBER, "Inyecciones", "8/8 en 5B · 5/8 fuertes en 5C"),
        (714, "Atenuación mecánica · γ = 0", LIGHT, "Al final · max |Δx| = 0,0 m", "10/16 medibles entre 5B y 5C"),
    ):
        region = (64, 372, 482, 695) if x < CX else (504, 372, 922, 695)
        c.label(x, 390, name, 30, color, "heavy", "center", region)
        c.label(x, 642, sub, 23, DUST, "semi", "center", region)
        c.label(x, 678, result, 26, INK, "semi", "center", region)


# V · La corona es un emblema. Conserva el orden, el giro y la convergencia
# de los cuerpos y reserva el centro para que ninguna letra quede tapada.
def crown_positions(nodes):
    f = np.arange(len(nodes))[:, None]
    nominal = np.arange(21)*TAU/21
    phase = np.arctan2(.65*nodes[..., 1]+.76*nodes[..., 2], nodes[..., 0])
    delta = np.arctan2(np.sin(phase-nominal), np.cos(phase-nominal))
    dist = np.linalg.norm(nodes, axis=-1)
    lock = np.clip((f-32)/75, 0, 1)
    lock = lock*lock*(3-2*lock)
    a = nominal + .72*(1-lock)*delta + .010*f + .14*np.sin(.024*f)
    spread = np.clip((dist-1.1)/4.6, 0, 1)*(1-lock)
    radius = 342+53*spread
    height = 208+27*spread
    z = .7*np.sin(a)+.3*nodes[..., 2]/dist
    return np.stack((CX+radius*np.cos(a), 621+height*np.sin(a), z), axis=-1)


def crown(c, src, f, t):
    points = src.tracks["crown"]
    view = points[f]
    xy = view[:, :2]
    contained(xy, (83, 380, 903, 862), "Corona V")
    # Distancia euclídea al rectángulo del emblema, incluidos sus vértices.
    delta = xy - np.clip(xy, (246, 526), (740, 726))
    c.clearance = float(np.linalg.norm(delta, axis=1).min())
    check(c.clearance > 24, f"Nodo sobre el emblema en {c.frame}")
    if not c.paint:
        return
    halo(c, CX, 621, 380, (7, 43, 52))
    c.start_curves((80, 370, 906, 873))
    for i in range(6):
        a = (i-2.5)*.068 + .03*math.sin(t*5)
        poly(c, oval(CX, 621, 355+i*8, 182+i*6, a), TEAL if i % 2 else AMBER,
             1, 0, 84-i*7)
    for k in range(126):
        a = k*TAU/126 + t*.45
        u = np.array([math.cos(a), math.sin(a)])
        start = (CX, 621) + u*np.array([283, 160])
        poly(c, [start, start+u*(12 if k % 6 == 0 else 5)], LIGHT,
             2 if k % 6 == 0 else 1, alpha=149 if k % 6 == 0 else 84)
    for k in (1, 2, 4):
        for i in range(21):
            poly(c, [xy[i], xy[(i+k) % 21]], LIGHT, 2 if k == 1 else 1,
                 3 if k == 1 else 0, (201 if k == 1 else 72 if k == 2 else 35))
    c.finish_curves()
    for i in np.argsort(view[:, 2]):
        x, y, z = view[i]
        radius = round(7.5 + z*1.5)
        color = LIGHT if i % 3 else AMBER
        trail(c, points[max(0, f-13):f+1, i, :2], color, 3)
        poly(c, oval(x, y, radius+6, radius+6, n=36), color, 1, alpha=183)
        dot(c, x, y, radius, color)
    for s in (-1, 1):
        poly(c, [(CX+77*s, 648), (CX+143*s, 648)], AMBER, alpha=180)
    c.bloom()


def act_five(c, src, f, t):
    crown(c, src, f, t)
    region = (246, 526, 740, 726)
    c.label(CX, 577, "21 / 21", 84, INK, "title", "center", region)
    c.label(CX, 648, "SUITES", 29, AMBER, "heavy", "center", region)
    c.label(CX, 698, "168 decl. Lean 4 · 0 sorryAx · 202 entradas", 24, LIGHT, "semi", "center", region)
    x = 68
    parts = (("CUMPLE", LIGHT, 165), ("FALLA", ROSE, 377), ("INDET", DUST, 575), ("REV/CORR", AMBER, 796))
    for i, (key, col, middle) in enumerate(parts):
        n = src.summary["hipotesis"][key]
        # Cada tramo ocupa su fracción de las 42 hipótesis.
        end = x + round(n*832/42)
        if c.paint:
            c.draw.rounded_rectangle((x, 883, end, 893), 5, fill=col)
        x = end+6
        c.label(middle, 930, f"{n} {key}", 26, col, "heavy", "center")
        if c.paint and i < 3:
            c.draw.ellipse((parts[i][2]+103, 928, parts[i][2]+107, 932), fill=STEEL)
    badge = (68, 969, 918, 1047)
    c.panel(badge, 18, (40, 28, 21, 235), (210, 153, 87, 231))
    c.label(CX, 1008, "INDETERMINADO · 0 agujeros blancos confirmados", 32, PEACH, "heavy", "center", badge)
    c.label(CX, 1088, "GitHub · Zenodo · Revisión y contraejemplos bienvenidos",
            27, DUST, "semi", "center")


DRAW_ACT = (act_one, act_two, act_three, act_four, act_five)


def compose(src, frame, paint=True):
    check(0 <= frame < FRAMES, f"Cuadro inexistente {frame}")
    idx = next(i for i, a in enumerate(ACTS) if a.start <= frame < a.stop)
    act = ACTS[idx]
    f = frame-act.start
    c = Canvas(frame, paint)
    DRAW_ACT[idx](c, src, f, f/(act.stop-act.start-1))
    overlay(c, act, f)
    return c


def audit_sequence(src):
    """Recorre todas las posiciones sin crear 720 mapas de píxeles."""
    boxes = []
    ink, min_gap = 0, math.inf
    completed = []
    for gf in range(FRAMES):
        c = compose(src, gf, paint=False)
        ink += c.ink_count
        boxes.extend(box for box, _ in c.labels)
        if hasattr(c, "clearance"):
            min_gap = min(min_gap, c.clearance)
        if gf in SAMPLES[1::2]:
            completed.append(gf)
    bounds = np.asarray(boxes)
    extent = [*bounds.min(0)[:2].tolist(), *bounds.max(0)[2:].tolist()]
    widths = [max(row[2][-1][-1] for row in code_rows(a))-CODE[0] for a in ACTS]
    return {"cuadros_revisados": FRAMES, "zona": SAFE, "envolvente_textos": extent,
            "cajas_texto_y_filas": len(boxes), "sellos_de_tinta": ink,
            "desbordes": 0, "choques_de_texto": 0, "anchos_lean_px": widths,
            "filas_lean": [len(code_rows(a)) for a in ACTS],
            "lean_completo": completed, "distancia_minima_nodo_emblema_px": round(min_gap, 3)}


def put_tile(sheet, gf, image):
    # Una columna por acto. Arriba se ve la escritura y abajo el texto final.
    i = SAMPLES.index(gf)
    tile = image.resize(TILE, Image.Resampling.LANCZOS)
    sheet.paste(tile, (i//2*TILE[0], i%2*TILE[1]))


def contact_sheet():
    return Image.new("RGB", (5*TILE[0], 2*TILE[1]), BG)


def preview(src):
    sheet = contact_sheet()
    start = time.perf_counter_ns()
    # Coste fijo explícito, independiente de la cantidad de cuadros solicitada.
    background()
    star_catalog()
    shell_light()
    planet(round(float(src.tracks["a2_earth_r"][0])*108))
    lean_glass()
    init = (time.perf_counter_ns()-start)/1e9
    samples = []
    for gf in SAMPLES:
        start = time.perf_counter_ns()
        image = compose(src, gf).image
        samples.append((time.perf_counter_ns()-start)/1e9)
        check(image.size == (W, H) and image.mode == "RGB", "Formato incorrecto")
        put_tile(sheet, gf, image)
    warm = []
    start_all = time.perf_counter_ns()
    for gf in WARM:
        start = time.perf_counter_ns()
        image = compose(src, gf).image
        warm.append((time.perf_counter_ns()-start)/1e9)
    elapsed = (time.perf_counter_ns()-start_all)/1e9
    mean = elapsed/len(WARM)
    output = HERE / "hoja_contacto_reel_9x16_preview.png"
    check(sheet.size == (2160, 1536), "Tamaño de hoja incorrecto")
    sheet.save(output, format="PNG", compress_level=4)
    with Image.open(output) as saved:
        check(saved.size == sheet.size and saved.mode == "RGB", "La hoja guardada no coincide")
        saved.verify()
    info = {"preparacion_recursos_s": init, "muestras": SAMPLES,
            "tiempos_10_s": samples, "suma_10_s": sum(samples), "media_10_s": sum(samples)/len(samples),
            "calientes": WARM, "tiempos_20_s": warm, "total_20_s": elapsed, "media_20_s": mean,
            "maximo_20_s": max(warm), "objetivo_s": .35, "cumple": mean < .35,
            "hoja": output.name, "dimensiones": sheet.size, "png_individuales": 0}
    print(json.dumps(info, ensure_ascii=False, indent=2))
    check(mean < .35, f"Tiempo medio superior al objetivo {mean:.9f} s/cuadro")


def milliseconds(frame):
    return round(frame*1000/FPS)


def srt_time(frame):
    minutes, ms = divmod(milliseconds(frame), 60000)
    seconds, ms = divmod(ms, 1000)
    return f"00:{minutes:02d}:{seconds:02d},{ms:03d}"


def subtitle_text():
    lines = []
    for i, act in enumerate(ACTS):
        mid = (act.start+act.stop)//2
        for j, (a, b) in enumerate(((act.start, mid), (mid, act.stop))):
            lines.extend([str(2*i+j+1), f"{srt_time(a)} --> {srt_time(b)}", act.subtitles[j], ""])
    return "\n".join(lines)+"\n"


def chapter_text():
    lines = [";FFMETADATA1", "title=VIDA Pathfinder & Quantum — 9:16",
             "artist=Miguel Elías Flores", "comment=Analogía mecánica ilustrativa · "+ENGINE]
    for act in ACTS:
        lines.extend(("[CHAPTER]", "TIMEBASE=1/1000", f"START={milliseconds(act.start)}",
                      f"END={milliseconds(act.stop)}", "title="+act.tag))
    return "\n".join(lines)+"\n"


def ffmpeg_command(chapters, video):
    return [
        "ffmpeg", "-hide_banner", "-loglevel", "error", "-nostdin", "-y",
        "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", f"{W}x{H}", "-framerate", str(FPS),
        "-i", "pipe:0", "-i", str(chapters), "-map", "0:v:0", "-map_metadata", "1",
        "-map_chapters", "1", "-an",
        "-vf", "scale=in_range=full:out_range=tv:out_color_matrix=bt709,format=yuv420p",
        "-colorspace", "bt709", "-color_primaries", "bt709", "-color_trc", "bt709",
        "-c:v", "libx264", "-threads", "2", "-preset", "medium", "-crf", "12",
        "-g", "48", "-keyint_min", "24", "-movflags", "+faststart", str(video),
    ]


def render_full(src, args, report):
    target = args.out_mp4
    paths = (target, args.out_srt, args.out_contact, args.out_meta)
    check(len({path.resolve() for path in paths}) == 4, "Las salidas deben ser archivos distintos")
    for path in paths:
        path.parent.mkdir(parents=True, exist_ok=True)
    sheet = contact_sheet()
    # Ambos temporales nacen junto al MP4, incluso si el sistema usa C: para TEMP.
    fd, name = tempfile.mkstemp(prefix="reel-", suffix=".tmp.mp4", dir=target.parent)
    os.close(fd)
    tmp = Path(name)
    chapters = tmp.with_suffix(".ffmeta")
    start = time.perf_counter()
    try:
        chapters.write_text(chapter_text(), encoding="utf-8", newline="\n")
        flags = getattr(subprocess, "CREATE_NO_WINDOW", 0) | getattr(subprocess, "IDLE_PRIORITY_CLASS", 0)
        # Se hereda stderr para que FFmpeg pueda informar errores sin bloquear la tubería.
        with subprocess.Popen(ffmpeg_command(chapters, tmp), stdin=subprocess.PIPE,
                              stdout=subprocess.DEVNULL, creationflags=flags) as proc:
            try:
                with proc.stdin as stream:
                    for gf in range(FRAMES):
                        image = compose(src, gf).image
                        if gf in SAMPLES:
                            put_tile(sheet, gf, image)
                        stream.write(image.tobytes("raw", "RGB"))
                        if (gf+1) % 120 == 0:
                            print(f"Enviados {gf+1}/{FRAMES} cuadros", flush=True)
                rc = proc.wait()
            except BaseException:
                if proc.poll() is None:
                    proc.kill()
                proc.wait()
                raise
        check(rc == 0 and tmp.stat().st_size > 0, f"Error de FFmpeg {rc}")
        os.replace(tmp, target)
    finally:
        chapters.unlink(missing_ok=True)
        tmp.unlink(missing_ok=True)
    elapsed = time.perf_counter()-start
    args.out_srt.write_text(subtitle_text(), encoding="utf-8", newline="\n")
    sheet.save(args.out_contact, format="PNG", compress_level=4)
    report.update({"mp4": str(target), "srt": str(args.out_srt), "contact_sheet": str(args.out_contact),
                   "bytes": target.stat().st_size, "sha256": digest(target),
                   "render_con_codificacion_s": elapsed, "audio": False, "color": "BT.709 yuv420p",
                   "codec": "libx264", "crf": 12, "motor": ENGINE,
                   "nota": "Analogía mecánica ilustrativa de cuerpos rígidos. XRT es esquemático."})
    args.out_meta.write_text(json.dumps(report, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
    print(f"Vídeo terminado en {elapsed:.3f} s. SHA-256 {report['sha256']}")


def arguments():
    # Construir una ruta no abre el archivo. La vista previa no consulta las
    # carpetas de publicación ni la unidad externa, aunque no estén montadas.
    publication = HERE.parent.parent / "outputs" / "VIDA-Pathfinder-publicacion-abierta-v1"
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--preview-only", action="store_true", help="Sólo la hoja local y las mediciones")
    parser.add_argument("--data-dir", type=Path, default=HERE,
                        help="Carpeta con las entradas abiertas (npz, json, csv, FACTS_GROUND_TRUTH.md)")
    parser.add_argument("--out-mp4", type=Path,
                        default=r"<BACKUP_DIR>")
    parser.add_argument("--out-srt", type=Path,
                        default=publication/"video"/"VIDA-Pathfinder-Quantum-30s-Reel-9x16.srt")
    parser.add_argument("--out-contact", type=Path,
                        default=publication/"figuras"/"hoja_contacto_reel_9x16.png")
    parser.add_argument("--out-meta", type=Path, default=HERE/"reel_mezzanine_meta.json")
    return parser.parse_args()


def main():
    global DATA_DIR
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    args = arguments()
    DATA_DIR = args.data_dir.resolve()
    src = load_sources()
    markers = [milliseconds(a.start) for a in ACTS] + [milliseconds(ACTS[-1].stop)]
    check(markers == [0, 6000, 12500, 18500, 24500, 30000] and
          all(a.stop == b.start for a, b in zip(ACTS, ACTS[1:])) and
          chapter_text().count("TIMEBASE=1/1000") == 5 and subtitle_text().count(" --> ") == 10,
          "La temporización no coincide con el guion")
    report = {"width": W, "height": H, "fps": FPS, "frames": FRAMES,
              "duration_s": FRAMES/FPS, "capitulos_ms": markers,
              "fuentes": src.summary, "glifos": audit_fonts(), "geometria": audit_sequence(src)}
    print(json.dumps(report, indent=2, ensure_ascii=False), flush=True)
    if args.preview_only:
        preview(src)
    else:
        render_full(src, args, report)


if __name__ == "__main__":
    main()





