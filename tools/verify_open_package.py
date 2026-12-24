"""Offline verifier for the open VIDA Pathfinder & Quantum v1.0.0 package."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
FORBIDDEN_WORDS = (
    "notae-internae",
    "notas-internas",
    "adjuntos-locales",
    "pintura-miguel",
    "darts-admin",
    "@gmail.com",
    "gho_",
    "users\\alner",
    "users/alner",
)
VQ_ORDER = (
    "PrimerFoton",
    "LimiteClic",
    "RegionBlanca",
    "VidaQuantum",
    "ParesCausales",
    "Retorno",
    "VidaQuantumCompleta",
    "Ejemplo",
)
PF_SAMPLE = (
    "CorteTriple",
    "Nivel45Blanco",
    "AsimetriaFred",
    "EcosHorizonte",
    "StackingEcos",
)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as fh:
        for blk in iter(lambda: fh.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            j = src.find("\n", i)
            i = n if j == -1 else j
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def check_axioms(log_path: Path) -> tuple[int, bool]:
    txt = log_path.read_text("utf-8-sig", errors="replace")
    if "sorryAx" in txt:
        return 0, False
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    lines = [ln for ln in txt.splitlines() if "depends on axioms" in ln or "does not depend on any axioms" in ln]
    for ln in lines:
        if "depends on axioms:" in ln:
            rhs = ln.split("depends on axioms:", 1)[1]
            mm = re.search(r"\[(.*?)\]", rhs)
            if not mm:
                return len(lines), False
            used = {x.strip() for x in mm.group(1).split(",") if x.strip()}
            if not used.issubset(allowed):
                return len(lines), False
    m = re.search(r"OK 3/3:\s*(\d+)\s+declaraciones\s+`#print axioms`\s+verificadas", txt)
    if m:
        return int(m.group(1)), True
    if log_path.name == "Ejemplo.log":
        return 0, ("Vida.Quantum." in txt and "error" not in txt.lower())
    return len(lines), len(lines) > 0


def compile_lean_modules(lean_bin: str, packages_dir: str | None) -> int:
    libs: list[str] = []
    if packages_dir:
        pdir = Path(packages_dir)
        if pdir.is_dir():
            for pkg in sorted(pdir.iterdir()):
                cand = pkg / ".lake" / "build" / "lib" / "lean"
                if cand.is_dir():
                    libs.append(str(cand))
    inherited = [x for x in os.environ.get("LEAN_PATH", "").split(os.pathsep) if x]
    if not any((Path(x) / "Mathlib").is_dir() for x in libs + inherited):
        raise SystemExit("Compiled Mathlib not found. Pass --packages <path-to-.lake/packages> or set LEAN_PATH.")

    compiled = 0
    vq_dir = ROOT / "lean/vida_quantum"
    pf_dir = ROOT / "lean/pathfinder"
    with TemporaryDirectory(prefix="vida_open_lean_") as tmp_olean:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([tmp_olean, str(vq_dir), str(pf_dir)] + libs + inherited)
        for mod in VQ_ORDER:
            src = vq_dir / f"{mod}.lean"
            out = Path(tmp_olean) / f"{mod}.olean"
            res = subprocess.run([lean_bin, "-j1", "-o", str(out), src.name], env=env, cwd=vq_dir, capture_output=True, text=True, timeout=360)
            combined = res.stdout + res.stderr
            assert res.returncode == 0, f"Lean failed on vida_quantum/{src.name}: {combined[:500]}"
            assert "sorryAx" not in combined, f"sorryAx detected in {src.name}"
            compiled += 1
        for mod in PF_SAMPLE:
            src = pf_dir / f"{mod}.lean"
            res = subprocess.run([lean_bin, "-j1", src.name], env=env, cwd=pf_dir, capture_output=True, text=True, timeout=360)
            combined = res.stdout + res.stderr
            assert res.returncode == 0, f"Lean failed on pathfinder/{src.name}: {combined[:500]}"
            assert "sorryAx" not in combined, f"sorryAx detected in {src.name}"
            compiled += 1
    return compiled


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--compile-lean", action="store_true")
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--packages", default=None)
    args = ap.parse_args()

    # 1. Verify SHA256SUMS.txt
    sums = ROOT / "SHA256SUMS.txt"
    assert sums.is_file(), "Missing SHA256SUMS.txt"
    n_checked = 0
    for line in sums.read_text("utf-8").splitlines():
        if not line.strip():
            continue
        expected, rel = line.split("  ", 1)
        fp = ROOT / rel
        assert fp.is_file(), f"Missing file in manifest: {rel}"
        actual = sha256_file(fp)
        assert actual == expected, f"SHA-256 mismatch on {rel}"
        n_checked += 1

    # 2. Verify 42-hypothesis matrix
    with (ROOT / "data/MATRIZ_HIPOTESIS_V3.csv").open(encoding="utf-8-sig", newline="") as fh:
        rows = list(csv.DictReader(fh))
    assert len(rows) == 42, f"Expected 42 hypotheses, got {len(rows)}"

    # 3. Verify 19 Lean files, all 19 archived axiom/check logs, and 0 sorry/admit/axiom in code
    lean_files = sorted((ROOT / "lean").rglob("*.lean"))
    assert len(lean_files) == 19, f"Expected 19 Lean files, got {len(lean_files)}"
    for lf in lean_files:
        code = strip_lean_comments(lf.read_text("utf-8-sig", errors="replace"))
        bad = re.findall(r"\b(?:sorry|sorryAx|admit|axiom)\b", code)
        assert not bad, f"Disallowed Lean keyword(s) in {lf.relative_to(ROOT)}: {bad}"
    log_files = sorted((ROOT / "lean").rglob("*.log"))
    assert len(log_files) == 19, f"Expected 19 Lean audit logs, got {len(log_files)}"
    audited_decls = 0
    for lp in log_files:
        cnt, ok = check_axioms(lp)
        assert ok, f"Axiom/log check failed on {lp.relative_to(ROOT)}"
        audited_decls += cnt
    assert audited_decls == 168, f"Expected 168 audited declarations across logs, got {audited_decls}"
    cat = json.loads((ROOT / "data/CATALOGO_LEAN_V3.json").read_text("utf-8"))
    assert cat["total_teoremas_serie_437"] == 168
    assert cat["total_ejemplos_serie_437"] == 3
    for mod in cat["modulos_serie_437"]:
        assert mod["limpio"] and not mod["sorryAx"]

    # 4. Scan text files for accidental private tokens and forbid native binaries
    for p in ROOT.rglob("*"):
        if ".git" in p.parts or not p.is_file():
            continue
        assert p.suffix.lower() not in {".pyd", ".dll", ".exe", ".so", ".dylib", ".cubin", ".ptx", ".vsim"}, f"Forbidden binary bundled: {p.relative_to(ROOT)}"

    for req in (
        "media/VIDA-Pathfinder-Quantum-30s.mp4",
        "media/VIDA-Pathfinder-Quantum-30s.srt",
        "media/VIDA-Pathfinder-Quantum-30s-Reel-9x16-HZV-Master.mp4",
        "media/VIDA-Pathfinder-Quantum-30s-Reel-9x16.srt",
        "media/scripts/render_video_30s_v4_astra.py",
        "media/scripts/render_reel_9x16_astra.py",
        "figures/hoja_contacto_video_30s.png",
        "figures/hoja_contacto_reel_9x16.png",
        "audits/ACTA_DOUBLE_CHECK_ASTRA63.md",
        "audits/HZV_REEL_MASTER_AUDIT.json",
        "audits/TRIPLE_CHECK_MATEMATICO_ASTRA63.md",
        "audits/TRIPLE_CHECK_MATEMATICO_ASTRA63.json",
    ):
        assert (ROOT / req).is_file(), f"Missing required release asset: {req}"

    leaks = []
    for p in ROOT.rglob("*"):
        if ".git" in p.parts or not p.is_file():
            continue
        if p.name == "verify_open_package.py":
            continue
        if p.suffix.lower() in {".md", ".txt", ".json", ".csv", ".py", ".lean", ".log", ".cff", ".srt", ".toml"}:
            low = p.read_text("utf-8", errors="ignore").lower()
            for w in FORBIDDEN_WORDS:
                if w in low:
                    # Allow only the public MIT copyright line of yyjson in THIRD-PARTY-NOTICES.md
                    if w == "@gmail.com" and p.name == "THIRD-PARTY-NOTICES.md" and "ibireme@gmail.com" in low and low.count("@gmail.com") == 1:
                        continue
                    leaks.append((str(p.relative_to(ROOT)), w))
    assert not leaks, f"Privacy check failed: {leaks}"

    # 5. Optional live Lean check (8 VIDA-Quantum modules + 5 Pathfinder modules)
    compiled = compile_lean_modules(args.lean, args.packages) if args.compile_lean else 0

    print(
        f"VERIFY_OPEN_PACKAGE=OK files={n_checked} lean_files={len(lean_files)} "
        f"theorems=168 examples=3 hypotheses={len(rows)} leaks=0 compiled={compiled}"
    )


if __name__ == "__main__":
    main()
