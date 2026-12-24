# ACTA REEL ASTRA 6.3 — VIDA Pathfinder & Quantum

**Resultado satisfactorio.** El renderizador vertical nativo está implementado, pasó la comprobación de sintaxis y completó las pruebas de `--preview-only`. El rendimiento medio fue de **0,06715602 segundos por fotograma**, ampliamente dentro del objetivo de 0,35 segundos.

## 1. Archivos entregados

| Archivo | Tamaño | Estado |
|---|---:|---|
| [render_reel_9x16_astra.py](trabajo/astra-reel-9x16/render_reel_9x16_astra.py) | 61.798 bytes | Implementado y comprobado |
| [hoja_contacto_reel_9x16_preview.png](trabajo/astra-reel-9x16/hoja_contacto_reel_9x16_preview.png) | 2.312.809 bytes | Generada y verificada |

Ambos archivos están dentro de `trabajo/astra-reel-9x16/`. El renderizador horizontal original `render_video_30s.py` permanece intacto.

### Hoja de contacto

Cada columna corresponde a un acto. La primera fila muestra la escritura progresiva de Lean y la segunda muestra los teoremas completos.

![Hoja de contacto del reel vertical de VIDA Pathfinder y Quantum](trabajo/astra-reel-9x16/hoja_contacto_reel_9x16_preview.png)

## 2. Especificaciones y geometría

| Comprobación | Resultado |
|---|---|
| Resolución nativa | 1080 × 1920 px |
| Relación de aspecto | 9:16 |
| Frecuencia | 24 fps |
| Fotogramas programados | 720 |
| Duración | 30,000 s |
| Actos | 5 |
| Hoja de contacto | 2160 × 1536 px |
| Distribución | 5 columnas × 2 filas |
| Tamaño de cada miniatura | 432 × 768 px |
| Comprobación `py_compile` | **Correcta** |
| Ejecución `--preview-only` | **Correcta, código de salida 0** |

### Auditoría de márgenes de Instagram

El script comprueba las posiciones de los textos durante los **720 fotogramas** mediante un recorrido geométrico que evita generar imágenes completas innecesarias.

| Control | Límite exigido | Resultado medido |
|---|---:|---:|
| Extremo izquierdo | ≥ 56 px | 56 px |
| Extremo derecho | ≤ 930 px | 930 px |
| Extremo superior | ≥ 220 px | 222 px |
| Extremo inferior | ≤ 1555 px | 1546 px |
| Cajas de texto y filas comprobadas | — | 16.670 |
| Desbordamientos | 0 | **0** |
| Colisiones entre textos | 0 | **0** |

La tarjeta de Lean ocupa `x = 56..930` e `y = 1138..1496`, con dimensiones de 874 × 358 píxeles.

También comprobé que los satélites permanecen separados del disco terrestre, que Suzaku se mantiene dentro del cono de sombra y que las estelas del frente de onda quedan ocultas detrás de sus etiquetas.

En el acto V, la distancia mínima entre el centro de un nodo y el rectángulo reservado para el emblema fue de **31,988 px**.

## 3. Auditoría tipográfica y Unicode

Se utilizó Georgia Bold a 50 px para los titulares, Consolas a 20 px para el código y Segoe UI Symbol como fuente de respaldo automática.

La comprobación se realizó con `getmask()` de Pillow, comparando cada símbolo con los caracteres que representan un glifo ausente en la fuente correspondiente.

| Control | Resultado |
|---|---:|
| Símbolos solicitados auditados | 39 |
| Símbolos no ASCII distintos utilizados en Lean | 18 |
| Símbolos solicitados ausentes en Consolas | 6 |
| Símbolos solicitados ausentes en Segoe UI Symbol | 0 |
| Sustituciones resueltas correctamente | 6 |
| Símbolos sin representación | **0** |

Los seis caracteres que requieren la fuente de respaldo son `ℝ ℕ ∈ ∀ ∃ ∧`.

El inventario completo comprobado es:

```text
ℝ ℕ ∑ ∈ ∀ ∃ ↔ ∧ ≤ ≠ ¬ α β γ η θ ρ λ χ
₁ ₂ ⁰ ¹ ² ³ ⁴ ⁵ ⁶ ⁷ ⁸ ⁹ ⁺ ⁻ ₊ ₋ − · × →
```

Revisé visualmente las cinco tarjetas a resolución nativa. No encontré cuadrados de sustitución tipográfica.

## 4. Fidelidad de los teoremas Lean 4

Los cinco bloques incluidos en el script se cotejan automáticamente con los textos literales de `FACTS_GROUND_TRUTH.md` antes de dibujar.

| Acto | Archivo | Líneas visibles | Anchura máxima | Fotograma completo |
|---|---|---:|---:|---:|
| I | `VidaQuantumCompleta.lean` | 5 | 600 px | 128 |
| II | `CorteTriple.lean` | 2 | 764 px | 282 |
| III | `Nivel45Blanco.lean` | 3 | 640 px | 428 |
| IV | `EcosHorizonte.lean` | 3 | 688 px | 572 |
| V | `StackingEcos.lean` | 4 | 638 px | 704 |

La anchura máxima permitida es de 826 px. La línea más larga conserva **62 px libres**.

Se preservaron las siguientes expresiones críticas.

```lean
Blanca.exterior
Blanca.interiorLuz
¬ Blanca.tramo r m a b
```

```lean
(llegada e bA ηA - llegada e bB ηB = (bB - bA) + (ηA - ηB)) ∧ ...
```

```lean
0 < G + X ∧ G + X ≠ 0
```

```lean
(∀ k : ℕ, 1 ≤ k → γ ^ k = 0) ∧
∑ k ∈ Finset.range (K + 1), (γ ^ 2) ^ k = 1
```

```lean
¬ ∃ dec : β → Bool, ∀ t : α, dec (obs t) = true ↔ P t
```

En el primer teorema dividí la condición `blanca` después de `∧` para conservar todos sus términos y mantener la legibilidad.

**Alcance de la verificación formal.** Los cinco textos coinciden con el documento de verdad fáctica autorizado. La indicación `v4.37.0-rc1 · #print axioms · 0 sorryAx` procede de ese expediente. No ejecuté una nueva compilación de Lean ni abrí archivos `.lean` externos al sandbox.

## 5. Comprobación científica por acto

### Acto I — VIDA Quantum

- 32 sondas clasificadas como salientes en el archivo de trayectorias.
- 18 sondas exteriores.
- 18/18 rebotes comprobados mediante los mínimos radiales.
- Radio mínimo exterior recalculado de **2,295825719833374 m**.
- Representación redondeada en pantalla de `2,30 m`.
- Superficie luminosa, trayectoria tridimensional, cámara orbital y estelas diferenciadas por profundidad.

**Precisión adicional.** Al terminar la simulación, 28 de las 32 sondas salientes se encuentran fuera del radio de la esfera. Conservé el rótulo solicitado `32 salientes`, sin atribuir un escape completo a las 32 ni modificar las posiciones originales para conseguirlo.

### Acto II — Corte triple

Se incorporaron los cuatro instrumentos, el frente de onda, la Tierra y el cono de sombra.

| Magnitud | Valor |
|---|---|
| Ráfagas visibles | 127 |
| Cortes abruptos | 0/127 |
| Demoras geométricas compatibles | 70/70 |
| Evento oculto | GRB 060614 |
| Elevación desde Suzaku | −42,11° |
| Código de ocultación | 2 |
| Demora Wind–Swift | +4,27 s |

Se incluyó el crédito `Órbita ilustrativa · python-atFunctions (ISAS/JAXA)`.

### Acto III — Swift/XRT y GWTC

Las dos poblaciones tienen áreas visuales independientes.

- **GWTC** presenta los 28 rotores, las 339/339 fusiones BBH con `ρ < 1` bajo espín inicial nulo y la correlación `ρ_s = +0,2246 < 0,25`, marcada como `FALLA`.
- **Swift/XRT** presenta las 49/55 ráfagas con persistencia superior a 10³ s, `p = 3,76×10⁻¹²` y la no detección XRT de GRB 140521A con prompt FRED ordinario.

La curva inferior está identificada expresamente como **tendencia esquemática**.

### Acto IV — Ecos post-horizonte

El gráfico utiliza directamente los **111 puntos** de `profile_real` del archivo `CALIBRACION_PILOTO_GW150914.json`.

- Intervalo horizontal de `60 ≤ Λ ≤ 500 t_M`.
- Separación entre muestras de 4 unidades.
- Escala vertical de `0 ≤ ρ ≤ 10,8`.
- Clasificación real `RINGDOWN_GR_SIN_ECO`.

| Perfil | Λ inyectada | Λ del máximo | ρ máxima exacta | Valor en pantalla |
|---|---:|---:|---:|---:|
| GW150914-v3 real | — | 164 | 3,6304609387111593 | 3,63 |
| Calibración 1 | 160 | 148 | 7,366957811758691 | 7,37 |
| Calibración 2 | 240 | 240 | 9,38259927327251 | 9,38 |

Los diamantes de calibración se sitúan en las coordenadas de los máximos recuperados. La primera inyección incluye una marca adicional en Λ = 160 para distinguir el valor introducido del valor recuperado.

**Omití la línea de umbral 5,8.** Aparecía en el renderizador de referencia, pero los datos autorizados no la acreditan como umbral bilateral.

También se incorporaron los resultados de los controles y de la búsqueda ampliada.

- 8/8 inyecciones recuperadas en 5B.
- 5/8 fuertes recuperadas en 5C.
- Desplazamiento final de absorción GR igual a 0,0 m.
- 0/16 candidatos bilaterales.
- Una alerta L1 en `GW190521_074359-v2`.
- `Λ = 1580`, `H1 = 0,356`, `L1 = 6,378`.
- 46,3 % del pico apilado y `p_stack = 0,015`.

El piloto 5B y la búsqueda 5C permanecen separados visualmente.

### Acto V — Protocolo Destino

La matriz CSV se leyó y se recontaron sus 42 registros.

| Clasificación agrupada | Hipótesis |
|---|---:|
| CUMPLE | 24 |
| FALLA | 12 |
| INDET | 4 |
| REV/CORR | 2 |
| **Total** | **42** |

La corona contiene los 21 nodos de Physika y conserva una zona central despejada para las 21/21 suites, las 168 declaraciones Lean 4 y las 202 entradas abiertas.

El veredicto final mostrado es **INDETERMINADO · 0 agujeros blancos confirmados**.

Los cinco actos conservan siempre visible el aviso `Analogía mecánica ilustrativa · Physika 0.2.0 (Jolt 5.7.0)`.

## 6. Rendimiento medido

Se utilizó el intérprete solicitado, con Python 3.11.9, NumPy 2.3.5 y Pillow 12.1.1.

La medición se realizó mediante `time.perf_counter_ns()`, que funciona como un cronómetro de alta precisión para medir el trabajo real del procesador.

### Diez fotogramas de la hoja de contacto

| Acto | Fotograma inicial | Tiempo | Fotograma asentado | Tiempo |
|---|---:|---:|---:|---:|
| I | 36 | 0,1270904 s | 128 | 0,0814872 s |
| II | 180 | 0,0780762 s | 282 | 0,0542236 s |
| III | 336 | 0,0981224 s | 428 | 0,0869001 s |
| IV | 480 | 0,0557337 s | 572 | 0,0522969 s |
| V | 624 | 0,0906087 s | 704 | 0,0683075 s |

### Resultado consolidado de la última ejecución

| Medición | Resultado |
|---|---:|
| Preparación de recursos gráficos reutilizables | 0,3711139 s |
| Dibujo de los 10 fotogramas | 0,7928467 s |
| Media de los 10 fotogramas | **0,07928467 s/fotograma** |
| Tiempo total de los 20 fotogramas adicionales | 1,3431204 s |
| Media de los 20 fotogramas adicionales | **0,06715602 s/fotograma** |
| Fotograma más lento del segundo ensayo | 0,0929422 s |
| Objetivo máximo | 0,3500000 s/fotograma |
| Resultado | **CUMPLE** |

El segundo ensayo cubrió los siguientes fotogramas.

```text
0, 48, 96, 143,
144, 196, 248, 299,
300, 348, 396, 443,
444, 492, 540, 587,
588, 632, 676, 719
```

El tiempo medio medido representa aproximadamente el **19,19 % del tiempo máximo permitido**.

La extrapolación para dibujar 720 cuadros es de unos 48,35 segundos. Es una estimación del dibujo en CPU. La codificación de FFmpeg y la escritura del MP4 añadirán tiempo.

## 7. Codificación y protección del disco

El modo completo quedó programado con las cuatro rutas predeterminadas solicitadas y sus argumentos configurables.

| Parámetro | Configuración |
|---|---|
| Entrada FFmpeg | Tubería directa `rgb24` |
| Códec | `libx264` |
| Calidad | CRF 12 |
| Preajuste | `medium` |
| Hilos | 2 |
| Espacio de color | BT.709 |
| Formato | `yuv420p` |
| GOP | 48 |
| Intervalo mínimo de fotograma clave | 24 |
| Audio | Desactivado |
| Inicio rápido | `+faststart` |
| Sustitución final del vídeo | Atómica mediante `os.replace` |
| Archivos temporales | En la carpeta de destino del MP4 |

Los cinco capítulos están definidos en milisegundos con `TIMEBASE=1/1000`.

| Acto | Inicio | Final |
|---|---:|---:|
| I | 0 | 6000 |
| II | 6000 | 12500 |
| III | 12500 | 18500 |
| IV | 18500 | 24500 |
| V | 24500 | 30000 |

El archivo temporal `.ffmeta` y el MP4 provisional se eliminan mediante `finally`, incluso si el proceso de codificación presenta un error.

### Auditoría efectiva de escritura durante la vista previa

Realicé una ejecución adicional con un registro de las operaciones de archivos de Python.

| Operación | Cantidad observada |
|---|---:|
| Escrituras de la hoja de contacto por ejecución | 1 |
| PNG individuales de fotogramas | **0** |
| Aperturas de archivos en `E:\` | **0** |
| Aperturas de archivos en `outputs\` | **0** |
| Creaciones de carpetas | **0** |
| Borrados o renombres | **0** |
| Subprocesos de codificación | **0** |
| Archivos `.pyc` generados por las pruebas | **0** |

La comprobación de `py_compile` se ejecutó conservando el código compilado en memoria.

## 8. Reproducción de la prueba

Desde la carpeta autorizada, el comando ejecutado fue:

```powershell
& 'python' `
  -B render_reel_9x16_astra.py --preview-only
```

El programa devuelve por consola el informe de geometría, cobertura Unicode, controles científicos y tiempos individuales de los 30 fotogramas de prueba.

### Huellas SHA-256 de los entregables

**`render_reel_9x16_astra.py`**

```text
2339adad8d3a69102835fc3630a7a38f3b0ef5558d4fb392aa8ca45df0d274a8
```

**`hoja_contacto_reel_9x16_preview.png`**

```text
854dcb477768a95c5ae23a2f0cabac722c6b2223b6b2b4ca935e11ac81b489ff
```

---

## Dictamen final

**APROBADO PARA LA SIGUIENTE ETAPA DE RENDERIZACIÓN COMPLETA.**

Quedaron comprobados el diseño vertical nativo, los márgenes de Instagram, la cobertura de símbolos matemáticos, la fidelidad textual de los cinco enunciados, los datos científicos suministrados y el rendimiento en CPU.

Por instrucción expresa, la ejecución se limitó a la vista previa. El MP4 completo, el SRT definitivo, la hoja de publicación y los metadatos finales quedan pendientes de la ejecución del modo completo. La codificación real con FFmpeg todavía debe verificarse en esa etapa.

Como práctica pequeña, puedes abrir la hoja de contacto al 100 % y comparar las dos imágenes de la cuarta columna. Ahí se aprecia cómo cambian las trayectorias de la cavidad mecánica mientras el perfil científico medido permanece fiel a sus datos originales.


---

## Addendum de Exportación y Masterización HZV v2.0.0

La copia original del sandbox (`trabajo/astra-reel-9x16/render_reel_9x16_astra.py`, SHA-256 `2339adad8d3a69102835fc3630a7a38f3b0ef5558d4fb392aa8ca45df0d274a8`) se conserva intacta. En la copia exportada (`outputs/VIDA-Pathfinder-publicacion-abierta-v1/metodo/render_reel_9x16_astra.py`) se aplicaron los siguientes ajustes puntuales antes del render completo de 720 cuadros:

1. **Tipografía de titulares (`cambriab.ttf`):** cambio de `"title": "georgiab"` a `"title": "cambriab"` (y `"serif": "cambria"`) para usar numerales alineados de altura uniforme (`0` = 34 px, `H` = 34 px frente a `o` = 25 px, 0 glifos faltantes), evitando que `0 ecos bilaterales.` y `0 confirmados.` puedan leerse como letra `o`.
2. **Portabilidad de entradas (`--data-dir`):** se agregó `--data-dir` (valor por defecto: la propia carpeta del script) para permitir reproducibilidad sin rutas personales fijas.
3. **Correcciones fácticas de revisión cruzada (Fases A y B):**
   - Acto II y subtítulo SRT #2: titular `127 ráfagas visibles.` / `0 cortes abruptos sostenidos.`; píldora `0/127 sostenidos · 70/70 favorecen demora geométrica`; subtítulo `70/70 controles favorecen la demora geométrica.`; encabezado de tarjeta `LEAN 4 · EXTRACTO · PRIMER CONJUNTIVO`.
   - Acto III y subtítulo SRT #3: titular `Dos poblaciones distintas.` / `Persiste la emisión en rayos X.`; bloque GWTC `GWTC (LVK/GWOSC): 339/339 BBH · ρ < 1 y χ_crit ≥ 0,85` y `χ_eff–η_tilde (n=330) · ρ_s = +0,2246 < 0,25` (`FALLA`); línea XRT `Cortos vs largos (>10⁴ s): p = 3,76×10⁻¹²`.
   - Acto IV: titular `16 fusiones estudiadas.` / `0 candidatos bilaterales.`; etiqueta superior derecha `Atenuación mecánica · γ = 0` y cierre `10/16 medibles entre 5B y 5C`; nota 5C separando pico bruto y suavizado: `Λ=1580 · H1=0,356 · L1=6,378 · 46,3% bruto (88,12) · suav. (70,93): p_stack=0,015`.
   - Acto V: desglose `24 CUMPLE · 12 FALLA · 4 INDET · 2 REV/CORR` y aviso permanente `Analogía mecánica ilustrativa · Physika 0.2.0 (Jolt 5.7.0)`.

### Verificación del render completo final y pipeline HZV v2.0.0 (con pérdida controlada)

- **Auditoría de los 720 cuadros:** `desbordes = 0`, `choques_de_texto = 0`, `envolvente_textos = [56, 222, 930, 1546]` (estrictamente dentro de `[56, 220, 930, 1555]`), `sin_glifo = 0`, `distancia_minima_nodo_emblema_px = 31,988`, verificación de glifos en `seguisb.ttf` sin faltantes (`[]`).
- **Mezzanine CRF 12 (respaldo local en `E:`):** `22.015.088 B`, `5.870.690 bps`, `1080×1920`, `24/1`, `720` cuadros, `30,000 s`, `69,157 s` totales con codificación FFmpeg, SHA-256 `1444fa6ed475bd4970068127e5a137ff90d7b77e3c441a316f4540d5c8aaff3c`.
- **Master HZV v2.0.0 (`Apache-2.0`, `--preset instagram --profile master --encoder x264 --device auto` -> CUDA GTX 1650, `475,42 fps` kernel):** remuxeado por copia exacta (`-c:v copy`) con 5 capítulos (`TIMEBASE=1/1000`), etiquetas `bt709` y `+faststart` en `video/VIDA-Pathfinder-Quantum-30s-Reel-9x16-HZV-Master.mp4` (`20.094.548 B`, `5.358.546 bps`, `ffmpeg -v error -xerror -f null -` código `0`, SHA-256 `d9b67d57c9541f02e521d9387d3a3ab3142762c2ea2158d157a7a7aebb8e1cbc`).
- **Fidelidad del master vs. mezzanine (compresión con pérdida):** `PSNR avg = 45,07 dB` (`Y = 43,82`, `U = 47,93`, `V = 53,32`), `SSIM All = 0,996273` (`Y = 0,996166`).
- **Prueba de estrés extrema `1,8 Mbps` (resultado honesto):**
  - Recompresión `1,8 Mbps` vs. mezzanine: `6.661.896 B`, `PSNR avg = 46,77 dB` (`Y = 45,73`), `SSIM All = 0,993677`.
  - Restauración HZV (`--preset instagram --profile master`) vs. mezzanine: `19.133.461 B`, `PSNR avg = 43,08 dB` (`Y = 41,82`), `SSIM All = 0,991433` (`ΔPSNR = -3,6885 dB`, `ΔSSIM = -0,002244`). Al tratarse de gráficos vectoriales sintéticos limpios sobre fondo oscuro (sin ruido ni bloques severos de cámara), el filtrado bilateral/deblock (`deblock_strength = 4`) suaviza trazos finos de 1 px y puntitos estelares respecto al mezzanine original.
- **Archivo nativo `.hzv` v2.0.0 (`--mode vida --vida-q 80`, con pérdida + verificación CRC-32):** `3.895.855 B` (`5,651×` menor que el mezzanine CRF 12 y `574,84×` menor que YUV420p bruto de `2.239.488.000 B`), `crc_all_passed = true` en `720/720` cuadros (`yuv_sha256 = 01d66aa2d837ee61f7bd6a2484cbe8b67bfdd1fc74487281a559bfdecd4bfe90`), SHA-256 `601dd518ede8356c80754121a7416a8182f1df7d248aac3d74690616eec56e6d`.
- **Inspección visual final:** revisadas a alta resolución tanto `figuras/hoja_contacto_reel_9x16.png` como fotogramas completos `1080×1920` extraídos del MP4 master procesado por HZV (cuadros `282`, `428` y `572`, Actos II, III y IV). Numerales alineados, fórmulas Lean 4 y tipografía nítidas, cero tofu, cero recortes y márgenes Instagram cumplidos.
