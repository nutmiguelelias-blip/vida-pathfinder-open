# Búsqueda de cortes abruptos en ráfagas gamma y ecos en ondas gravitacionales

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25603128.svg)](https://doi.org/10.5281/zenodo.25603128) [![Concept DOI](https://img.shields.io/badge/Concept%20DOI-10.5281%2Fzenodo.25603127-blue)](https://doi.org/10.5281/zenodo.25603127) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--6405--8422-A6CE39)](https://orcid.org/0009-0006-6405-8422)

**Pruebas observacionales y verificación formal en Lean 4 (`VIDA Pathfinder & Quantum`, v1.0.0)**

**Autor:** Miguel Elías Flores — Investigador aficionado independiente, México ([ORCID: 0009-0006-6405-8422](https://orcid.org/0009-0006-6405-8422))  
**DOI Zenodo `v1.0.0`:** [`10.5281/zenodo.25603128`](https://doi.org/10.5281/zenodo.25603128) | **DOI Conceptual (todas las versiones):** [`10.5281/zenodo.25603127`](https://doi.org/10.5281/zenodo.25603127)  
**Veredicto global:** `NO_EVIDENCIA_DE_AGUJERO_BLANCO_INDETERMINADO` (**0 candidatos confirmados**)  
**Guía en inglés:** [README.md](README.md)

## Nota de metadatos posterior a `v1.0.0`
El identificador ORCID (`0009-0006-6405-8422`) y las insignias/identificadores DOI de Zenodo se añadieron a `main` tras archivarse `v1.0.0` como registro Zenodo `25603128`. No se modificaron pruebas Lean 4, código científico, tablas, auditorías ni videos; la etiqueta `v1.0.0` permanece fijada al commit original (`2caf491b`).

## Qué contiene este paquete abierto
- **19 módulos Lean 4 (`v4.37.0-rc1`)** con **168 declaraciones auditadas + 3 ejemplos (`0 sorryAx`)** y sus registros `#print axioms` (`--compile-lean` recompila en vivo `13/19` módulos = `97/168` declaraciones catalogadas + `3` ejemplos; los `19/19` tienen registros archivados).
- **42 entradas de evaluación en `data/MATRIZ_HIPOTESIS_V3.csv`** (`24` familia `CUMPLE`, `12` familia `FALLA`, `4` indeterminada/inconcluyente/NA, `1` pendiente de revisión, `1` corregida), dando la misma visibilidad a los fallos y correcciones (`GRB 191031C`, `H_5C_2`, `H_5C_4`, `χ_eff–η̃`).
- **Cota de masa de Hawking en Nivel 5A:** `339/339` BBH cumplen `ρ < 1` (`M_f^2 > m_1^2 + m_2^2`, `0/339` violaciones `> 2σ`, CP95 unilateral `<= 0,880 %`) y `χ_crit >= 0,85` (el crecimiento estricto del área de Kerr exige además `|χ_f| < χ_crit`, válido para cualesquiera `|χ_1|,|χ_2| <= 1` según el Teorema 4 en Lean).
- **Tablas abiertas reducidas** de `Fermi/GBM`, `Swift/BAT`, `Swift/XRT`, `Konus-Wind`, `Suzaku/WAM` y `LVK/GWOSC`.
- **Adaptador de solo lectura en Python** para `python-atFunctions` de ISAS/JAXA (sin redistribuir binarios de terceros ni binarios nativos `.dll`/`.cubin`/`.pyd`/`.exe`).
- **Video horizontal 16:9 v4 de 30 s (`1920×1080`, `24 fps`)** con teoremas reales en Lean 4 en vivo y animaciones 3D creadas con `Physika 0.2.0` como *analogía mecánica ilustrativa* (`media/VIDA-Pathfinder-Quantum-30s.mp4`, `.srt`, hoja de contacto y `audits/ACTA_DOUBLE_CHECK_ASTRA63.md`).
- **Reel vertical 9:16 Instagram de 30 s (`1080×1920`, `24 fps`)** masterizado con **HZV v2.0.0** (Apache-2.0, Miguel Elías Flores; entrega con pérdida H.264/HZV reportada honestamente, sin afirmar compresión sin pérdida) (`media/VIDA-Pathfinder-Quantum-30s-Reel-9x16-HZV-Master.mp4`, `.srt`, hoja de contacto y `audits/HZV_REEL_MASTER_AUDIT.json`).
- **Triple verificación matemática y visual independiente** en `audits/TRIPLE_CHECK_MATEMATICO_ASTRA63.md` y `.json`.

## Cómo verificar sin red
```bash
python -B tools/verify_open_package.py
```
