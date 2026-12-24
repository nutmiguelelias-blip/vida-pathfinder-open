import VidaQuantum

open Vida.Quantum

/- Archivo de un usuario de la biblioteca. Ejemplo concreto, sin nuevos axiomas. -/

-- Si de cada cien ensayos al menos ochenta registran señal y como máximo
-- cinco se extinguirían sin medir, la extinción universal no cabe incluso
-- admitiendo una desviación de dos puntos en la estadística lejana.
example (p s0 f : ℝ) (hp : p ≤ 1) (hs : s0 ≤ 1)
    (hmin : (80:ℝ)/100 ≤ p) (hmax : f ≤ (5:ℝ)/100) :
    ¬ (1 - f - (2:ℝ)/100 ≤ Clic.total p 0 s0) := by
  exact Clic.imposible_con_margen hp hs hmin hmax (by norm_num)

-- En un laboratorio plano y con c = 1, el pulso de prueba se emite
-- en el instante 4,5. A registró un primer fotón en 3. B está a 8.
example : (3:ℝ) < 4.5 + 8 ∧ (4.5:ℝ) + 8 < 2*3+8 ∧
    0 < (4.5+8) - (3:ℝ) ∧ (4.5+8) - (3:ℝ) < 3+8 := by
  exact Clic.pulso_testigo (a := 3) (b := 8) (s := 4.5) (by norm_num) (by norm_num) (by norm_num)

-- Signos de expansión en una solución clásica saliente en r = m = 1.
example : 0 < Blanca.exterior 1 ∧ 0 < Blanca.interiorLuz 1 1 :=
  Blanca.testigo_blanco.1

#check Vida.Quantum.parada_finita
#check Vida.Quantum.limite_primer_foton
#check Vida.Quantum.Blanca.no_entra
