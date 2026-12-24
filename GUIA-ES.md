# Búsqueda de cortes abruptos en ráfagas gamma y ecos en ondas gravitacionales

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25603128.svg)](https://doi.org/10.5281/zenodo.25603128) [![Concept DOI](https://img.shields.io/badge/Concept%20DOI-10.5281%2Fzenodo.25603127-blue)](https://doi.org/10.5281/zenodo.25603127) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--6405--8422-A6CE39)](https://orcid.org/0009-0006-6405-8422) [![License](https://img.shields.io/badge/License-MITNC--1.0-amber)](LICENSE)

**Pruebas observacionales y verificación formal en Lean 4 [43,44] (`VIDA Pathfinder & Quantum`, `v1.0.1` — Ancla de Serie Vol. 19)**

**Autor:** Miguel Elías Flores — Investigador aficionado independiente, México ([ORCID: 0009-0006-6405-8422](https://orcid.org/0009-0006-6405-8422))  
**Artículo visual principal (4 páginas, doble capa):** [`00-Paper-Vol-19-vida-pathfinder-open.pdf`](00-Paper-Vol-19-vida-pathfinder-open.pdf)  
**DOI Zenodo `v1.0.0`:** [`10.5281/zenodo.25603128`](https://doi.org/10.5281/zenodo.25603128) | **DOI Conceptual (todas las versiones):** [`10.5281/zenodo.25603127`](https://doi.org/10.5281/zenodo.25603127)  
**Veredicto global:** `NO_EVIDENCIA_DE_AGUJERO_BLANCO_INDETERMINADO` (**0 candidatos confirmados**)  
**Guía en inglés:** [README.md](README.md)

## Nota de versión (`v1.0.0` → `v1.0.1`)
`v1.0.0` permanece archivada en Zenodo (registro `25603128`, commit `2caf491b`). La edición `v1.0.1` añade el artículo visual de 4 páginas `00-Paper-Vol-19-vida-pathfinder-open.pdf`, citas académicas en línea `[1–47]` y la bibliografía externa categorizada (`0` autocitas) sin alterar pruebas Lean 4, código científico, tablas, auditorías ni videos.

## Qué contiene este paquete abierto
- **19 módulos Lean 4 (`v4.37.0-rc1`) [43] + Mathlib [44]** con **168 declaraciones auditadas + 3 ejemplos (`0 sorryAx`)** y sus registros `#print axioms` (`--compile-lean` recompila en vivo `13/19` módulos = `97/168` declaraciones catalogadas + `3` ejemplos; los `19/19` tienen registros archivados). Incluyen álgebra formal de métricas Vaidya [21], Kerr [22], cota de área de Hawking [23], horizontes de Hayward [24], no-señalización y desigualdad de Bell [38,39].
- **42 entradas de evaluación en `data/MATRIZ_HIPOTESIS_V3.csv`** (`24` familia `CUMPLE`, `12` familia `FALLA`, `4` indeterminada/inconcluyente/NA, `1` pendiente de revisión, `1` corregida), dando la misma visibilidad a los fallos y correcciones (`GRB 191031C`, `H_5C_2`, `H_5C_4`, `χ_eff–η̃`). Cotas binomiales exactas vía Clopper–Pearson [45] y calibración de pronósticos vía puntaje de Brier [46].
- **Niveles 1–3 (`Corte Triple`):** `127` ráfagas (`elv > 5°`) de `Fermi/GBM` [1,2], `Swift/BAT` [3–5], `Konus-Wind` [9,10] y `Suzaku/WAM` [11,12] con triangulación IPN [13], `python-atFunctions` [14] y `HEAsoft` [15]: `0/127` cortes abruptos sostenidos más allá de emisión de alta latitud / curvatura [16,17]; `GRB 060614` [20] ocultada por la Tierra en Suzaku (`−42,1143°`, código `2`).
- **Nivel 4 (`Swift/XRT` [6–8]):** `49/55` (`N_nuevo_triple`) sobreviven `> 10³ s`; cortas (`14/45`) vs. largas (`49/51`) `> 10⁴ s` (Fisher unilateral `p = 3,76×10⁻¹²`); `GRB 140521A` sin detección XRT con pulso FRED [18] ordinario en BAT (`T90 = 9,88 s`) coherente con cierre estándar de posbrillo [19].
- **Nivel 5A (`GWTC` área/espín):** `339/339` BBH de GW150914 [29], GWTC-1 [30], GWTC-2.1 [31], GWTC-3 [32] y datos abiertos O3 [33] cumplen la cota de compatibilidad de masa de Hawking [23,34] `ρ < 1` (`M_f² > m₁² + m₂²`, `0/339` violaciones `> 2σ`, CP95 unilateral `<= 0,880 %` [45]) y `χ_crit >= 0,85` para agujeros negros de Kerr [22] (el crecimiento estricto del área exige además `|χ_f| < χ_crit`, válido para cualesquiera `|χ₁|,|χ₂| <= 1` según el Teorema 4 en Lean); efecto *hang-up* orbital [25] `χ_eff–η̃` (`n=330`): `ρ_s = +0,2246 < 0,25` (`FALLA`).
- **Nivel 5B (`ecos-gw-01`):** `16` eventos BBH reales O1–O3 (`2,50 s`, contexto de túnel B2WH [26] y ecos [35–37]): `0/16` candidatos (`8` GR, `8` bajo SNR; CP95 `<= 17,08 %` / `<= 31,24 %` [45], `p = 0,282`), `0/16` falsos positivos, `8/8` inyecciones, consenso `40/40`.
- **Nivel 5C (`ecos-gw-02`):** plantillas `2PN TaylorF2` [27] – `IMRPhenom` [28] (`8,00 s` + apilamiento): `0/16` candidatos bilaterales (`1` alerta monodetección L1 en `GW190521_074359-v2`, distinta de GW190521 03:02 UTC; `p_stack = 0,015`), unión medible `5B+5C = 10/16` (`H_5C_2 FALLA`), `2/16` alertas monodetección de ruido fuera de fuente (`p_stack_ctrl = 0,1782`), inyección débil `N=4` (`p = 0,0195 > 10⁻³`, `H_5C_4 FALLA`), consenso `44/44`.
- **`VIDA-Quantum v0.1.0`:** `57` teoremas + `3` ejemplos bajo no-señalización/Bell [38,39]; `1 031 926 374` ensayos de NIST [40] carecen de lectura de supervivencia del emisor; `1 146` coincidencias dobles en `3 825 860` heraldos del conjunto de Sekatski et al. [41,42].
- **Visualizaciones compañeras de 30 s:** video horizontal 16:9 v4 (`1920×1080`, `24 fps`, `13 022 790 B`) y reel vertical 9:16 Instagram masterizado con **HZV v2.0.0** (Apache-2.0, entrega **con pérdida** H.264/HZV reportada honestamente: PSNR `45,0728 dB`, SSIM `0,996273`, sin afirmar compresión sin pérdida), usando **Physika 0.2.0 (`Jolt Physics 5.7.0`)** [47] únicamente como *analogía mecánica ilustrativa*. Sin binarios nativos (`.dll`/`.cubin`/`.pyd`/`.exe`).
- **Triple verificación matemática y visual independiente** en `audits/TRIPLE_CHECK_MATEMATICO_ASTRA63.md` y `.json`.

## Cómo verificar sin red
```bash
python -B tools/verify_open_package.py
```

---

## Referencias externas verificadas (`[1–47]`, `0` autocitas)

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

## Cómo citar (APA y BibTeX)

**APA:** Flores, M. E. (2026). *Searching for Abrupt Cutoffs in Gamma-Ray Bursts and Echoes in Gravitational Waves — Observational Tests and Formal Verification in Lean 4* (Version 1.0.1) [Preprint / Software]. Zenodo / V.I.D.A. Open Science Series, Vol. 19. https://doi.org/10.5281/zenodo.25603127 (archivo v1.0.0: https://doi.org/10.5281/zenodo.25603128). ORCID: https://orcid.org/0009-0006-6405-8422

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
