# Searching for Abrupt Cutoffs in Gamma-Ray Bursts and Echoes in Gravitational Waves

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25603128.svg)](https://doi.org/10.5281/zenodo.25603128) [![Concept DOI](https://img.shields.io/badge/Concept%20DOI-10.5281%2Fzenodo.25603127-blue)](https://doi.org/10.5281/zenodo.25603127) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--6405--8422-A6CE39)](https://orcid.org/0009-0006-6405-8422)

**Observational Tests and Formal Verification in Lean 4 (`VIDA Pathfinder & Quantum`, v1.0.0)**

**Author:** Miguel Elías Flores — Independent amateur researcher, Mexico ([ORCID: 0009-0006-6405-8422](https://orcid.org/0009-0006-6405-8422))  
**Zenodo `v1.0.0` DOI:** [`10.5281/zenodo.25603128`](https://doi.org/10.5281/zenodo.25603128) | **Concept DOI (all versions):** [`10.5281/zenodo.25603127`](https://doi.org/10.5281/zenodo.25603127)  
**Global verdict:** `NO_EVIDENCIA_DE_AGUJERO_BLANCO_INDETERMINADO` (**0 confirmed white-hole candidates**)  
**License (original work):** `LicenseRef-MITNC-1.0` (see `LICENSE` and `THIRD-PARTY-NOTICES.md`)  
**Spanish guide:** [GUIA-ES.md](GUIA-ES.md)

> **Post-v1.0.0 Metadata Note:** The ORCID (`0009-0006-6405-8422`) and Zenodo DOI badges/identifiers
> were added to `main` after `v1.0.0` was archived as Zenodo record `25603128`. No Lean 4 proofs,
> scientific code, datasets, audit logs, or video binaries were modified; the `v1.0.0` tag remains
> pinned to the original release commit (`2caf491b`).

> **Independent replication, critical review, and counterexamples are welcome.**  
> No institutional endorsement by ISAS/JAXA, NASA, UKSSDC, Ioffe Institute, LVK/GWOSC, or NIST is implied.

---

## Companion 30-Second Visualizations (16:9 v4 + 9:16 Instagram HZV Master)

- **Horizontal 16:9 v4:** [`media/VIDA-Pathfinder-Quantum-30s.mp4`](media/VIDA-Pathfinder-Quantum-30s.mp4) (`1920x1080`, `24 fps`, `720` frames = `30.000 s`, silent with live Lean 4 theorems, 5 chapters)
  - Subtitles: [`media/VIDA-Pathfinder-Quantum-30s.srt`](media/VIDA-Pathfinder-Quantum-30s.srt)
  - Contact sheet: [`figures/hoja_contacto_video_30s.png`](figures/hoja_contacto_video_30s.png)
  - Render script: [`media/scripts/render_video_30s_v4_astra.py`](media/scripts/render_video_30s_v4_astra.py)
  - Double-check audit: [`audits/ACTA_DOUBLE_CHECK_ASTRA63.md`](audits/ACTA_DOUBLE_CHECK_ASTRA63.md)
- **Vertical 9:16 Instagram Reel (HZV v2.0.0 Master):** [`media/VIDA-Pathfinder-Quantum-30s-Reel-9x16-HZV-Master.mp4`](media/VIDA-Pathfinder-Quantum-30s-Reel-9x16-HZV-Master.mp4) (`1080x1920`, `24 fps`, `720` frames = `30.000 s`, safe-zone compliant, mastered with HZV v2.0.0 Apache-2.0 — lossy H.264/HZV delivery, never claimed lossless)
  - Subtitles: [`media/VIDA-Pathfinder-Quantum-30s-Reel-9x16.srt`](media/VIDA-Pathfinder-Quantum-30s-Reel-9x16.srt)
  - Contact sheet: [`figures/hoja_contacto_reel_9x16.png`](figures/hoja_contacto_reel_9x16.png)
  - Render script: [`media/scripts/render_reel_9x16_astra.py`](media/scripts/render_reel_9x16_astra.py)
  - HZV master audit: [`audits/HZV_REEL_MASTER_AUDIT.json`](audits/HZV_REEL_MASTER_AUDIT.json)
- **Independent Mathematical Triple-Check:** [`audits/TRIPLE_CHECK_MATEMATICO_ASTRA63.md`](audits/TRIPLE_CHECK_MATEMATICO_ASTRA63.md) & [`audits/TRIPLE_CHECK_MATEMATICO_ASTRA63.json`](audits/TRIPLE_CHECK_MATEMATICO_ASTRA63.json)

> **Modeling disclaimer:** 3D animations use **Physika 0.2.0 (`Jolt 5.7.0`)** strictly as an
> *illustrative mechanical analogy* (rigid-body kinematics and elastic/damped contacts). Physika does
> not solve Einstein's field equations, Vaidya/Schwarzschild metrics, or quantum mechanics.

---

## Key Quantitative Summary (42 Evaluation Entries)

Across **42 evaluation entries in `data/MATRIZ_HIPOTESIS_V3.csv`**, **24 are `CUMPLE`-family**,
**12 are `FALLA`-family**, **4 are indeterminate/inconclusive/NA**, **1 is pending review** (`REVISAR_CORTES_O_COBERTURA`),
and **1 is corrected** (`CORREGIDO_A_0`, notably `GRB 191031C`, where two omitted flares had been parsed as zero in an earlier reader).

| Level / Campaign | Dataset / Tool | Measured Result | Honest Status |
|---|---|---|---|
| Levels 1–3 (`Corte Triple`) | `Fermi/GBM`, `Swift/BAT`, `Konus-Wind`, `Suzaku/WAM` + `python-atFunctions` | `127` bursts (`elv > 5 deg`): `0/127` sustained abrupt cutoffs; `70/70` secondary synchrony controls favor `tau_geom` in cross-correlation (`p = 8.47e-22`; `38/69` blind edges within `+-0.512 s`). `GRB 060614` Earth-occulted from Suzaku (`-42.1143 deg`, code `2`). | `FALLA` for cutoff claim; `CUMPLE` for geometry |
| Level 4 (`Swift/XRT`) | Public UKSSDC XRT curves | `49/55` (`N_nuevo_triple`) survive `> 10^3 s`; short (`14/45`) vs. long (`49/51`) `> 10^4 s` one-sided Fisher `p = 3.76e-12`; `GRB 140521A` XRT non-detection with ordinary BAT `T90 = 9.88 s` FRED prompt curve. | Ordinary emission |
| Level 5A (`GWTC` Area/Spin) | LVK/GWOSC catalog | `339/339` BBH satisfy the Hawking mass-compatibility bound `rho < 1` (`M_f^2 > m_1^2 + m_2^2`, `0/339` violations `> 2 sigma`, one-sided CP95 `<= 0.880%`) and `chi_crit >= 0.85` (strict Kerr-area growth also requires `|chi_f| < chi_crit`, valid for any `|chi_1|,|chi_2| <= 1` per Lean Theorem 4); `chi_eff-eta_tilde` (`n=330`) `rho_s = +0.2246 < 0.25`. | Area `CUMPLE`; hang-up `FALLA` |
| Level 5B (`ecos-gw-01`) | `16` real O1–O3 BBH `h(t)` (`2.50 s`) | `0/16` real candidates (`8` GR, `8` low SNR; one-sided CP95 `<= 17.08%` (`0/16` processed) / `<= 31.24%` (`0/8` measurable), `p = 0.282`); `0/16` FP; `8/8` injections recovered; `40/40` blind consensus. | Null GR (`CUMPLE`) |
| Level 5C (`ecos-gw-02`) | `2PN TaylorF2-IMRPhenom` (`8.00 s` + stacking) | `0/16` bilateral candidates; `1` mono-detector L1 alert (`GW190521_074359-v2`, distinct from GW190521 03:02 UTC), contributing `46.3%` of the raw stacked peak (`88.12`) at `Lambda=1580`; smoothed stacked peak (`70.93`) has `p_stack = 0.015`. Union measurable `5B+5C = 10/16` (`H_5C_2 FALLA`). `0/16` bilateral coherent FP (`2/16` off-source controls triggered mono-detector noise alerts; `p_stack_ctrl = 0.1782`); `5/8` strong injections (`6/6` measurable `err=0`); weak `N=4` stack peaks at `580` (`p=0.0195 > 1e-3`, `H_5C_4 FALLA`). `44/44` consensus. | `3/5 CUMPLE`, `2/5 FALLA` |
| `VIDA-Quantum v0.1.0` | Lean 4 + NIST Bell + Sekatski et al. | `57` theorems + `3` examples; `1,031,926,374` NIST trials lack emitter-survival readout; `1,146` double coincidences in `3,825,860` heralds. | Conditional math only |

---

## Formal Verification in Lean 4 (`v4.37.0-rc1`)

This release includes **19 unique `.lean` files** (`lean/vida_quantum/` and `lean/pathfinder/`) plus
their `#print axioms` / `#check` audit logs, totaling **168 verified declarations + 3 examples (`0 sorryAx`)**,
using only standard Lean axioms (`Classical.choice`, `Quot.sound`, `propext`).
`tools/verify_open_package.py` verifies all 19 archived logs and scans all 19 `.lean` sources for `sorry`/`admit`/`axiom` outside comments;
passing `--compile-lean` live-recompiles **13/19 modules** (`8` VIDA-Quantum + `5` Pathfinder = **97/168 catalogued declarations + 3 examples**; all `19/19` have archived Lean `v4.37.0-rc1` axiom logs).
Every theorem proves a **conditional mathematical statement** under explicit definitions and premises;
none of them claim to prove empirical physics without observational evidence.

---

## Quick Verification (Offline, One Command)

```bash
python -B tools/verify_open_package.py
```

To also recompile the standalone Lean 4 modules locally (requires Lean `v4.37.0-rc1` + Mathlib):

```bash
python -B tools/verify_open_package.py --compile-lean --lean /path/to/lean
```

## Privacy and Excluded Internal Paths

To protect private notes, correspondence, personal attachments, and internal blind-box seals,
**528 local internal paths** recorded in our workspace boundary list were excluded prior to packaging.
All **19 Lean 4 proofs**, the **42-hypothesis matrix**, the **reduced archival summary tables**,
the **companion videos (16:9 v4 and 9:16 HZV Master)**, the **independent audit reports**, and the **SHA-256 verification suite** are included here in full.
Private workspace paths and native binaries (`atFunctions.pyd`, HEASoft, `physika.exe`, HZV `.dll`/`.cubin`) are omitted.

## Package Layout

- `lean/vida_quantum/` — 8 Lean 4 modules (57 theorems + 3 examples) + axiom audit logs
- `lean/pathfinder/` — 11 Lean 4 modules (111 theorems) + axiom audit logs
- `data/` — `MATRIZ_HIPOTESIS_V3.csv`, `CATALOGO_LEAN_V3.json`, `TABLA_ECOS_GW40.csv`, `TABLA_ECOS_GW44.csv`, null tests, and Physika trajectories `.npz`
- `audits/` — `TRIPLE_CHECK_MATEMATICO_ASTRA63.md/.json`, `ACTA_DOUBLE_CHECK_ASTRA63.md`, `HZV_REEL_MASTER_AUDIT.json`
- `src/atfunctions_adapter/` — pure-Python read-only adapter for ISAS/JAXA `python-atFunctions`
- `media/` — 16:9 v4 MP4, 9:16 Instagram HZV Master MP4, `.srt` subtitles, and reproducible simulation/render scripts
- `figures/` — summary plots and both video contact sheets (`16:9` and `9:16`)
- `tools/verify_open_package.py` — offline integrity, privacy, and Lean axiom verifier
- `SHA256SUMS.txt` — SHA-256 manifest of all released files
