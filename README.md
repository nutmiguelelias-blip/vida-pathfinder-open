# Searching for Abrupt Cutoffs in Gamma-Ray Bursts and Echoes in Gravitational Waves

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25603128.svg)](https://doi.org/10.5281/zenodo.25603128) [![Concept DOI](https://img.shields.io/badge/Concept%20DOI-10.5281%2Fzenodo.25603127-blue)](https://doi.org/10.5281/zenodo.25603127) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--6405--8422-A6CE39)](https://orcid.org/0009-0006-6405-8422) [![License](https://img.shields.io/badge/License-MITNC--1.0-amber)](LICENSE)

**Observational Tests and Formal Verification in Lean 4 [43,44] (`VIDA Pathfinder & Quantum`, `v1.0.1` — Series Anchor Vol. 19)**

**Author:** Miguel Elías Flores — Independent amateur researcher, Mexico ([ORCID: 0009-0006-6405-8422](https://orcid.org/0009-0006-6405-8422))  
**Lead visual paper (4 pages, Dual-Layer):** [`00-Paper-Vol-19-vida-pathfinder-open.pdf`](00-Paper-Vol-19-vida-pathfinder-open.pdf)  
**Zenodo `v1.0.0` Archive DOI:** [`10.5281/zenodo.25603128`](https://doi.org/10.5281/zenodo.25603128) | **Concept DOI (all versions):** [`10.5281/zenodo.25603127`](https://doi.org/10.5281/zenodo.25603127)  
**Global verdict:** `NO_EVIDENCIA_DE_AGUJERO_BLANCO_INDETERMINADO` (**0 confirmed white-hole candidates**)  
**License (original work):** `LicenseRef-MITNC-1.0` (see [`LICENSE`](LICENSE) and [`THIRD-PARTY-NOTICES.md`](THIRD-PARTY-NOTICES.md))  
**Spanish guide:** [GUIA-ES.md](GUIA-ES.md)

> **Version History (`v1.0.0` → `v1.0.1`):** `v1.0.0` was archived as Zenodo record `25603128` (Git tag pinned to commit `2caf491b`).
> `v1.0.1` is a scholarly citation edition adding the 4-page Dual-Layer lead paper PDF, inline scholarly citations `[1–47]`,
> and a 100%-external categorized bibliography (`0` self-citations) to `README.md`, `GUIA-ES.md`, `.zenodo.json`, and `CITATION.cff`.
> **No Lean 4 proofs, scientific code, datasets, audit logs, or MP4 binaries were modified.**

> **Independent replication, critical review, and counterexamples are welcome.**  
> No institutional endorsement by ISAS/JAXA, NASA, UKSSDC, Ioffe Institute, LVK/GWOSC, or NIST is implied.

---

## Companion 30-Second Visualizations (16:9 v4 + 9:16 Instagram HZV Master)

- **Horizontal 16:9 v4:** [`media/VIDA-Pathfinder-Quantum-30s.mp4`](media/VIDA-Pathfinder-Quantum-30s.mp4) (`1920x1080`, `24 fps`, `720` frames = `30.000 s`, silent with live Lean 4 [43,44] theorems, 5 chapters)
  - Subtitles: [`media/VIDA-Pathfinder-Quantum-30s.srt`](media/VIDA-Pathfinder-Quantum-30s.srt) | Contact sheet: [`figures/hoja_contacto_video_30s.png`](figures/hoja_contacto_video_30s.png)
  - Render script: [`media/scripts/render_video_30s_v4_astra.py`](media/scripts/render_video_30s_v4_astra.py) | Double-check audit: [`audits/ACTA_DOUBLE_CHECK_ASTRA63.md`](audits/ACTA_DOUBLE_CHECK_ASTRA63.md)
- **Vertical 9:16 Instagram Reel (HZV v2.0.0 Master):** [`media/VIDA-Pathfinder-Quantum-30s-Reel-9x16-HZV-Master.mp4`](media/VIDA-Pathfinder-Quantum-30s-Reel-9x16-HZV-Master.mp4) (`1080x1920`, `24 fps`, `720` frames = `30.000 s`, safe-zone compliant, mastered with HZV v2.0.0 Apache-2.0 — **lossy** H.264/HZV delivery, PSNR `45.0728 dB`, SSIM `0.996273`; never claimed lossless)
  - Subtitles: [`media/VIDA-Pathfinder-Quantum-30s-Reel-9x16.srt`](media/VIDA-Pathfinder-Quantum-30s-Reel-9x16.srt) | Contact sheet: [`figures/hoja_contacto_reel_9x16.png`](figures/hoja_contacto_reel_9x16.png)
  - Render script: [`media/scripts/render_reel_9x16_astra.py`](media/scripts/render_reel_9x16_astra.py) | HZV master audit: [`audits/HZV_REEL_MASTER_AUDIT.json`](audits/HZV_REEL_MASTER_AUDIT.json)
- **Independent Mathematical Triple-Check:** [`audits/TRIPLE_CHECK_MATEMATICO_ASTRA63.md`](audits/TRIPLE_CHECK_MATEMATICO_ASTRA63.md) & [`audits/TRIPLE_CHECK_MATEMATICO_ASTRA63.json`](audits/TRIPLE_CHECK_MATEMATICO_ASTRA63.json)

> **Modeling disclaimer:** 3D animations use **Physika 0.2.0 (`Jolt Physics 5.7.0`)** [47] strictly as an
> *illustrative mechanical analogy* (rigid-body kinematics and elastic/damped contacts). Physika does
> not solve Einstein's field equations, Vaidya [21]/Kerr [22] metrics, or quantum mechanics.

---

## Key Quantitative Summary (42 Evaluation Entries)

Across **42 evaluation entries in `data/MATRIZ_HIPOTESIS_V3.csv`**, **24 are `CUMPLE`-family**,
**12 are `FALLA`-family**, **4 are indeterminate/inconclusive/NA**, **1 is pending review** (`REVISAR_CORTES_O_COBERTURA`),
and **1 is corrected** (`CORREGIDO_A_0`, notably `GRB 191031C`, where two omitted flares had been parsed as zero in an earlier reader).
Exact binomial upper limits use Clopper–Pearson [45]; early-forecast scoring uses the Brier score [46].

![Escalera de niveles y matriz de veredictos](figures/fig2_escalera_niveles_v3.png)

| Level / Campaign | Dataset / Tool | Measured Result | Honest Status |
|---|---|---|---|
| Levels 1–3 (`Corte Triple`) | `Fermi/GBM` [1,2], `Swift/BAT` [3–5], `Konus-Wind` [9,10], `Suzaku/WAM` [11,12], IPN triangulation [13] + `python-atFunctions` [14] / `HEAsoft` [15] | `127` bursts (`elv > 5 deg`): `0/127` sustained abrupt cutoffs beyond relativistic-shell / curvature decay [16,17]; `70/70` secondary synchrony controls favor `tau_geom` in cross-correlation (`p = 8.47e-22`; `38/69` blind edges within `+-0.512 s`). `GRB 060614` [20] Earth-occulted from Suzaku (`-42.1143 deg`, code `2`). | `FALLA` for cutoff claim; `CUMPLE` for geometry |
| Level 4 (`Swift/XRT`) | Public UKSSDC XRT curves [6–8] & afterglow closure models [18,19] | `49/55` (`N_nuevo_triple`) survive `> 10^3 s`; short (`14/45`) vs. long (`49/51`) `> 10^4 s` one-sided Fisher `p = 3.76e-12`; `GRB 140521A` XRT non-detection with ordinary BAT `T90 = 9.88 s` FRED prompt curve [18] (Brier benchmark [46]). | Ordinary emission [19] |
| Level 5A (`GWTC` Area/Spin) | LVK/GWOSC GW150914 [29], GWTC-1 [30], GWTC-2.1 [31], GWTC-3 [32], O3 open data [33] | `339/339` BBH satisfy Hawking's mass-compatibility bound [23,34] `rho < 1` (`M_f^2 > m_1^2 + m_2^2`, `0/339` violations `> 2 sigma`, one-sided CP95 `<= 0.880%` [45]) and `chi_crit >= 0.85` for Kerr horizons [22] (strict area growth also requires `|chi_f| < chi_crit`, valid for any `|chi_1|,|chi_2| <= 1` per Lean Theorem 4); orbital hang-up test [25] `chi_eff-eta_tilde` (`n=330`) `rho_s = +0.2246 < 0.25`. | Area `CUMPLE`; hang-up `FALLA` |
| Level 5B (`ecos-gw-01`) | `16` real O1–O3 BBH `h(t)` [29–33] (`2.50 s`, ringdown/echo context [26,35–37]) | `0/16` real candidates (`8` GR, `8` low SNR; one-sided CP95 `<= 17.08%` (`0/16` processed) / `<= 31.24%` (`0/8` measurable) [45], `p = 0.282`); `0/16` FP; `8/8` injections recovered; `40/40` blind consensus. | Null GR (`CUMPLE`) |
| Level 5C (`ecos-gw-02`) | `2PN TaylorF2` [27] – `IMRPhenom` [28] (`8.00 s` + stacking, echo protocols [35–37]) | `0/16` bilateral candidates; `1` mono-detector L1 alert (`GW190521_074359-v2`, distinct from GW190521 03:02 UTC), contributing `46.3%` of the raw stacked peak (`88.12`) at `Lambda=1580`; smoothed stacked peak (`70.93`) has `p_stack = 0.015`. Union measurable `5B+5C = 10/16` (`H_5C_2 FALLA`). `0/16` bilateral coherent FP (`2/16` off-source controls triggered mono-detector noise alerts; `p_stack_ctrl = 0.1782`); `5/8` strong injections (`6/6` measurable `err=0`); weak `N=4` stack peaks at `580` (`p=0.0195 > 1e-3`, `H_5C_4 FALLA`). `44/44` consensus. | `3/5 CUMPLE`, `2/5 FALLA` |
| `VIDA-Quantum v0.1.0` | Lean 4 [43,44] + Bell/no-signaling [38,39] + NIST Bell [40] + Sekatski et al. [41,42] | `57` theorems + `3` examples (incl. Vaidya [21] and Hayward [24] horizon algebra); `1,031,926,374` NIST trials [40] lack emitter-survival readout; `1,146` double coincidences in `3,825,860` heralds [41,42]. | Conditional math only |

![Veredictos matriz v3](figures/fig3_veredictos_matriz_v3.png)

---

## Formal Verification in Lean 4 (`v4.37.0-rc1`)

This release includes **19 unique `.lean` files** (`lean/vida_quantum/` and `lean/pathfinder/`) built with Lean 4 [43] and Mathlib [44], plus
their `#print axioms` / `#check` audit logs, totaling **168 verified declarations + 3 examples (`0 sorryAx`)**,
using only standard Lean axioms (`Classical.choice`, `Quot.sound`, `propext`).
Key geometric modules formalize Vaidya [21], Kerr [22], Hawking [23], and Hayward [24] trapping-horizon algebra (plus classical Misner–Sharp mass-energy remarks in source comments alongside [24] and Schwarzschild limits), as well as Bell [38] and no-signaling [39] constraints.
`tools/verify_open_package.py` verifies all 19 archived logs and scans all 19 `.lean` sources for `sorry`/`admit`/`axiom` outside comments;
passing `--compile-lean` live-recompiles **13/19 modules** (`8` VIDA-Quantum + `5` Pathfinder = **97/168 catalogued declarations + 3 examples**; all `19/19` have archived Lean `v4.37.0-rc1` axiom logs).
Every theorem proves a **conditional mathematical statement** under explicit definitions and premises;
none of them claim to prove empirical physics without observational evidence.

![Corpus Lean 4 v3](figures/fig1_corpus_lean_v3.png)

---

## Quick Verification (Offline, One Command)

```bash
python -B tools/verify_open_package.py
```

To also recompile the standalone Lean 4 modules locally (requires Lean `v4.37.0-rc1` [43] + Mathlib [44]):

```bash
python -B tools/verify_open_package.py --compile-lean --lean /path/to/lean
```

## Privacy and Excluded Internal Paths

To protect private notes, correspondence, personal attachments, and internal blind-box seals,
**528 local internal paths** recorded in our workspace boundary list were excluded prior to packaging.
All **19 Lean 4 proofs**, the **42-hypothesis matrix**, the **reduced archival summary tables**,
the **companion videos (16:9 v4 and 9:16 HZV Master)**, the **independent audit reports**, and the **SHA-256 verification suite** are included here in full.
Private workspace paths and native binaries (`atFunctions.pyd`, HEASoft, `physika.exe`, HZV `.dll`/`.cubin`) are omitted.
Additional open-source runtime dependencies (`NumPy`, `SciPy`, `FFmpeg`, `Physika 0.2.0` wrapper) and the author's own codec (`HZV v2.0.0`, Apache-2.0, excluded from the external reference list below to avoid self-citation padding) are documented in [`THIRD-PARTY-NOTICES.md`](THIRD-PARTY-NOTICES.md).

## Package Layout

- `00-Paper-Vol-19-vida-pathfinder-open.pdf` — 4-page Dual-Layer visual paper with inline citations `[1–47]`
- `lean/vida_quantum/` — 8 Lean 4 modules (57 theorems + 3 examples) + axiom audit logs
- `lean/pathfinder/` — 11 Lean 4 modules (111 theorems) + axiom audit logs
- `data/` — `MATRIZ_HIPOTESIS_V3.csv`, `CATALOGO_LEAN_V3.json`, `TABLA_ECOS_GW40.csv`, `TABLA_ECOS_GW44.csv`, null tests, and Physika trajectories `.npz`
- `audits/` — `TRIPLE_CHECK_MATEMATICO_ASTRA63.md/.json`, `ACTA_DOUBLE_CHECK_ASTRA63.md`, `HZV_REEL_MASTER_AUDIT.json`
- `src/atfunctions_adapter/` — pure-Python read-only adapter for ISAS/JAXA `python-atFunctions` [14]
- `media/` — 16:9 v4 MP4, 9:16 Instagram HZV Master MP4, `.srt` subtitles, and reproducible simulation/render scripts
- `figures/` — summary plots and both video contact sheets (`16:9` and `9:16`)
- `tools/verify_open_package.py` — offline integrity, privacy, and Lean axiom verifier
- `SHA256SUMS.txt` — SHA-256 manifest of all released files

---

## References

> **100% external scholarly credit:** All 47 entries below are external peer-reviewed papers, public observatory catalogs, datasets, or open tools (`0` self-citations). Classical textbook tests (Fisher exact test, Spearman rank correlation) and source-comment mentions of Misner–Sharp mass-energy alongside Hayward [24] are acknowledged in text.

### A. Space Missions, Instruments & Public Catalogs (`[1-13]`)

1. **[1]** Meegan, C., Lichti, G., Bhat, P. N., et al. (2009). The Fermi Gamma-Ray Burst Monitor. The Astrophysical Journal, 702(1), 791–804. https://doi.org/10.1088/0004-637X/702/1/791
2. **[2]** von Kienlin, A., Meegan, C. A., Paciesas, W. S., et al. (2020). The Fourth Fermi-GBM Gamma-Ray Burst Catalog: A Decade of Data. The Astrophysical Journal, 893(1), 46. https://doi.org/10.3847/1538-4357/ab7a18
3. **[3]** Gehrels, N., Chincarini, G., Giommi, P., et al. (2004). The Swift Gamma-Ray Burst Mission. The Astrophysical Journal, 611(2), 1005–1020. https://doi.org/10.1086/422091
4. **[4]** Barthelmy, S. D., Barbier, L. M., Cummings, J. R., et al. (2005). The Burst Alert Telescope (BAT) on the SWIFT Midex Mission. Space Science Reviews, 120(3–4), 143–164. https://doi.org/10.1007/s11214-005-5096-3
5. **[5]** Lien, A., Sakamoto, T., Barthelmy, S. D., et al. (2016). The Third Swift Burst Alert Telescope Gamma-Ray Burst Catalog. The Astrophysical Journal, 829(1), 7. https://doi.org/10.3847/0004-637X/829/1/7
6. **[6]** Burrows, D. N., Hill, J. E., Nousek, J. A., et al. (2005). The Swift X-Ray Telescope. Space Science Reviews, 120(3–4), 165–195. https://doi.org/10.1007/s11214-005-5097-2
7. **[7]** Evans, P. A., Beardmore, A. P., Page, K. L., et al. (2009). Methods and Results of an Automatic Analysis of a Complete Sample of Swift-XRT Observations of GRBs. Monthly Notices of the Royal Astronomical Society, 397(3), 1177–1201. https://doi.org/10.1111/j.1365-2966.2009.14913.x
8. **[8]** Willingale, R., Starling, R. L. C., Beardmore, A. P., Tanvir, N. R., & O'Brien, P. T. (2013). Calibration of X-ray absorption in our Galaxy, the contribution of molecular hydrogen. Monthly Notices of the Royal Astronomical Society, 431(1), 394–404. https://doi.org/10.1093/mnras/stt175
9. **[9]** Aptekar, R. L., Frederiks, D. D., Golenetskii, S. V., et al. (1995). Konus-W Gamma-Ray Burst Experiment for the GGS Wind Spacecraft. Space Science Reviews, 71(1–4), 265–272. https://doi.org/10.1007/BF00751332
10. **[10]** Tsvetkova, A., Frederiks, D., Golenetskii, S., et al. (2017). The Konus-Wind Catalog of Gamma-Ray Bursts with Known Redshifts. I. Bursts Detected in the Triggered Mode. The Astrophysical Journal, 850(2), 161. https://doi.org/10.3847/1538-4357/aa96af
11. **[11]** Mitsuda, K., Bautz, M., Inoue, H., et al. (2007). The X-Ray Observatory Suzaku. Publications of the Astronomical Society of Japan, 59(SP1), S1–S7. https://doi.org/10.1093/pasj/59.sp1.S1
12. **[12]** Yamaoka, K., Endo, Y., Enoto, T., et al. (2009). Design and In-Orbit Performance of the Suzaku Wide-Band All-Sky Monitor. Publications of the Astronomical Society of Japan, 61(SP1), S35–S53. https://doi.org/10.1093/pasj/61.sp1.S35
13. **[13]** Hurley, K., Pal'shin, V. D., Aptekar, R. L., et al. (2013). The Interplanetary Network Supplement to the Fermi GBM Catalog of Cosmic Gamma-Ray Bursts. The Astrophysical Journal Supplement Series, 207(2), 39. https://doi.org/10.1088/0067-0049/207/2/39

### B. Orbital Geometry Software & GRB Theory (`[14-20]`)

14. **[14]** ISAS/JAXA C-SODA & DARTS (2024). python-atFunctions: Python Bindings for the Suzaku/ASCA Orbital and Attitude Geometry Library (atFunctions). https://darts.isas.jaxa.jp/software/python-atFunctions
15. **[15]** NASA High Energy Astrophysics Science Archive Research Center (HEASARC) (2014). HEAsoft: Unified Release of FTOOLS and XANADU. Astrophysics Source Code Library, record ascl:1408.004.
16. **[16]** Fenimore, E. E., Madras, C. D., & Nayakshin, S. (1996). Expanding Relativistic Shells and Gamma-Ray Burst Temporal Structure. The Astrophysical Journal, 473(2), 998–1012. https://doi.org/10.1086/178210
17. **[17]** Kumar, P., & Panaitescu, A. (2000). Afterglow Emission from Naked Gamma-Ray Bursts. The Astrophysical Journal Letters, 541(2), L51–L54. https://doi.org/10.1086/312905
18. **[18]** Norris, J. P., Bonnell, J. T., Kazanas, D., Scargle, J. D., Hakkila, J., & Giblin, T. W. (2005). Long-Lag, Wide-Pulse Gamma-Ray Bursts. The Astrophysical Journal, 627(1), 324–345. https://doi.org/10.1086/430294
19. **[19]** Zhang, B., Fan, Y. Z., Dyks, J., et al. (2006). Physical Processes Shaping Gamma-Ray Burst X-Ray Afterglow Light Curves: Theoretical Implications from the Swift X-Ray Telescope Observations. The Astrophysical Journal, 642(1), 354–370. https://doi.org/10.1086/500723
20. **[20]** Gehrels, N., Norris, J. P., Barthelmy, S. D., et al. (2006). A new gamma-ray burst classification scheme from GRB 060614. Nature, 444(7122), 1044–1046. https://doi.org/10.1038/nature05376

### C. General Relativity, Waveforms, GWTC & Echo Searches (`[21-37]`)

21. **[21]** Vaidya, P. C. (1951). The Gravitational Field of a Radiating Star. Proceedings of the Indian Academy of Sciences - Section A, 33(5), 264–276. https://doi.org/10.1007/BF03173260
22. **[22]** Kerr, R. P. (1963). Gravitational Field of a Spinning Mass as an Example of Algebraically Special Metrics. Physical Review Letters, 11(5), 237–238. https://doi.org/10.1103/PhysRevLett.11.237
23. **[23]** Hawking, S. W. (1971). Gravitational Radiation from Colliding Black Holes. Physical Review Letters, 26(21), 1344–1346. https://doi.org/10.1103/PhysRevLett.26.1344
24. **[24]** Hayward, S. A. (1994). General Laws of Black-Hole Dynamics. Physical Review D, 49(12), 6467–6474. https://doi.org/10.1103/PhysRevD.49.6467
25. **[25]** Campanelli, M., Lousto, C. O., & Zlochower, Y. (2006). Spinning-Black-Hole Binaries: The Orbital Hang-Up. Physical Review D, 74(4), 041501(R). https://doi.org/10.1103/PhysRevD.74.041501
26. **[26]** Haggard, H. M., & Rovelli, C. (2015). Quantum-Gravity Effects Outside the Horizon Spark Black to White Hole Tunneling. Physical Review D, 92(10), 104020. https://doi.org/10.1103/PhysRevD.92.104020
27. **[27]** Buonanno, A., Iyer, B. R., Ochsner, E., Pan, Y., & Sathyaprakash, B. S. (2009). Comparison of Post-Newtonian Templates for Compact Binary Inspiral Signals in Gravitational-Wave Detectors. Physical Review D, 80(8), 084043. https://doi.org/10.1103/PhysRevD.80.084043
28. **[28]** Khan, S., Husa, S., Hannam, M., Ohme, F., Pürrer, M., Forteza, X. J., & Bohé, A. (2016). Frequency-domain gravitational waves from nonprecessing black-hole binaries. II. A phenomenological model for the advanced detector era. Physical Review D, 93(4), 044007. https://doi.org/10.1103/PhysRevD.93.044007
29. **[29]** Abbott, B. P., et al. (LIGO Scientific Collaboration and Virgo Collaboration) (2016). Observation of Gravitational Waves from a Binary Black Hole Merger. Physical Review Letters, 116(6), 061102. https://doi.org/10.1103/PhysRevLett.116.061102
30. **[30]** Abbott, B. P., et al. (LIGO Scientific and Virgo Collaborations) (2019). GWTC-1: A Gravitational-Wave Transient Catalog of Compact Binary Mergers Observed by LIGO and Virgo during the First and Second Observing Runs. Physical Review X, 9(3), 031040. https://doi.org/10.1103/PhysRevX.9.031040
31. **[31]** Abbott, R., et al. (LIGO Scientific and Virgo Collaborations) (2024). GWTC-2.1: Deep Extended Catalog of Compact Binary Coalescences Observed by LIGO and Virgo during the First Half of the Third Observing Run. Physical Review D, 109(2), 022001. https://doi.org/10.1103/PhysRevD.109.022001
32. **[32]** Abbott, R., et al. (LIGO Scientific, Virgo, and KAGRA Collaborations) (2023). GWTC-3: Compact Binary Coalescences Observed by LIGO and Virgo during the Second Part of the Third Observing Run. Physical Review X, 13(4), 041039. https://doi.org/10.1103/PhysRevX.13.041039
33. **[33]** Abbott, R., et al. (LIGO Scientific, Virgo, and KAGRA Collaborations) (2023). Open Data from the Third Observing Run of LIGO, Virgo, KAGRA, and GEO. The Astrophysical Journal Supplement Series, 267(2), 29. https://doi.org/10.3847/1538-4365/acdc9f
34. **[34]** Isi, M., Farr, W. M., Giesler, M., Scheel, M. A., & Teukolsky, S. A. (2021). Testing the Black-Hole Area Law with GW150914. Physical Review Letters, 127(1), 011103. https://doi.org/10.1103/PhysRevLett.127.011103
35. **[35]** Cardoso, V., Franzin, E., & Pani, P. (2016). Is the Gravitational-Wave Ringdown a Probe of the Event Horizon? Physical Review Letters, 116(17), 171101. https://doi.org/10.1103/PhysRevLett.116.171101
36. **[36]** Abedi, J., Dykaar, H., & Afshordi, N. (2017). Echoes from the Abyss: Tentative Evidence for Planck-Scale Structure at Black Hole Horizons. Physical Review D, 96(8), 082004. https://doi.org/10.1103/PhysRevD.96.082004
37. **[37]** Westerweck, J., Nielsen, A. B., Fischer-Birnholtz, O., et al. (2018). Low Significance of Evidence for Black Hole Echoes in Gravitational Wave Data. Physical Review D, 97(12), 124037. https://doi.org/10.1103/PhysRevD.97.124037

### D. Quantum Foundations, Bell Tests & Single-Photon Benchmarking (`[38-42]`)

38. **[38]** Bell, J. S. (1964). On the Einstein Podolsky Rosen Paradox. Physics Physique Fizika, 1(3), 195–200. https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195
39. **[39]** Ghirardi, G. C., Rimini, A., & Weber, T. (1980). A General Argument against Superluminal Transmission through the Quantum Mechanical Measurement Process. Lettere al Nuovo Cimento, 27(10), 293–298. https://doi.org/10.1007/BF02817189
40. **[40]** Shalm, L. K., Meyer-Scott, E., Christensen, B. G., et al. (2015). Strong Loophole-Free Test of Local Realism. Physical Review Letters, 115(25), 250402. https://doi.org/10.1103/PhysRevLett.115.250402
41. **[41]** Sekatski, P., Oudot, E., Caspar, P., Thew, R. T., & Sangouard, N. (2022). Benchmarking single-photon sources from an auto-correlation measurement. Quantum, 6, 875. https://doi.org/10.22331/q-2022-12-13-875
42. **[42]** Sekatski, P., Oudot, E., Caspar, P., Thew, R. T., & Sangouard, N. (2022). Benchmarking single-photon sources from an auto-correlation measurement [Data set]. Zenodo. https://doi.org/10.5281/zenodo.7245446

### E. Formal Verification, Exact Statistics & Rigid-Body Engine (`[43-47]`)

43. **[43]** de Moura, L., & Ullrich, S. (2021). The Lean 4 Theorem Prover and Programming Language. In Automated Deduction – CADE 28 (LNCS 12699, pp. 625–635). Springer. https://doi.org/10.1007/978-3-030-79876-5_37
44. **[44]** The mathlib Community (2020). The Lean Mathematical Library. In Proceedings of CPP 2020 (pp. 367–381). ACM. https://doi.org/10.1145/3372885.3373824
45. **[45]** Clopper, C. J., & Pearson, E. S. (1934). The Use of Confidence or Fiducial Limits Illustrated in the Case of the Binomial. Biometrika, 26(4), 404–413. https://doi.org/10.1093/biomet/26.4.404
46. **[46]** Brier, G. W. (1950). Verification of Forecasts Expressed in Terms of Probability. Monthly Weather Review, 78(1), 1–3. https://doi.org/10.1175/1520-0493(1950)078<0001:VOFEIT>2.0.CO;2
47. **[47]** Rouwé, J. (2021–2026). Jolt Physics: A Multi-Core Friendly Rigid Body Physics and Collision Detection Library (via Physika 0.2.0). https://github.com/jrouwe/JoltPhysics

---

## How to Cite (APA & BibTeX)

**APA:** Flores, M. E. (2026). *Searching for Abrupt Cutoffs in Gamma-Ray Bursts and Echoes in Gravitational Waves — Observational Tests and Formal Verification in Lean 4* (Version 1.0.1) [Preprint / Software]. Zenodo / V.I.D.A. Open Science Series, Vol. 19 (Series Anchor). https://doi.org/10.5281/zenodo.25603127 (v1.0.0 archive: https://doi.org/10.5281/zenodo.25603128). ORCID: https://orcid.org/0009-0006-6405-8422

```bibtex
@misc{flores_2026_vida_pathfinder_open_v19,
  author       = {Flores, Miguel El{\'i}as},
  title        = {Searching for Abrupt Cutoffs in Gamma-Ray Bursts and Echoes in Gravitational Waves -- Observational Tests and Formal Verification in Lean 4},
  year         = {2026},
  version      = {1.0.1},
  publisher    = {Zenodo},
  howpublished = {Zenodo preprint and reproducible open archive (V.I.D.A. Open Science Series, Vol. 19)},
  doi          = {10.5281/zenodo.25603127},
  note         = {Concept DOI (resolves to latest version); v1.0.0 archive DOI: 10.5281/zenodo.25603128; ORCID: 0009-0006-6405-8422; License: MIT + NO CLAUDE (LicenseRef-MITNC-1.0)},
  url          = {https://doi.org/10.5281/zenodo.25603127}
}
```
