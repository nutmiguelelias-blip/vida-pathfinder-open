import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Ejemplo sintético de cuantiles interpolados. Cada celda [i, i+1) distribuye
su cuenta uniformemente. La posición del máximo usa el centro de la única
celda de mayor cuenta. Se trabaja sobre tiempos reales, sin redondearlos.
-/

namespace Interpolado

def temprana : List ℕ :=
  [7, 6, 1, 1, 1, 20, 5, 1, 1, 1, 1, 1, 1, 1, 4, 18, 18, 18, 18, 18, 16, 13, 12, 14, 3]
def tardia : List ℕ :=
  [7, 6, 1, 1, 1, 13, 12, 1, 1, 1, 1, 1, 1, 1, 4, 18, 18, 18, 18, 18, 16, 20, 5, 14, 3]

def EnCelda (i : ℕ) (t : ℝ) : Prop := (i : ℝ) ≤ t ∧ t < (i : ℝ) + 1

noncomputable def centro (i : ℕ) : ℝ := (i : ℝ) + 1 / 2

/-- Suma de las celdas anteriores más la fracción recorrida de la celda actual. -/
noncomputable def acumulado (xs : List ℕ) (i : ℕ) (t : ℝ) : ℝ :=
  ((xs.take i).sum : ℝ) + (t - (i : ℝ)) * xs.getD i 0

/-- Se alcanza p % en t y, para cada tiempo real anterior de cualquier celda,
el acumulado es estrictamente menor. La serie debe tener señal positiva. -/
def PrimerCruce (xs : List ℕ) (p : ℕ) (t : ℝ) : Prop :=
  0 < xs.sum ∧
  (∃ i : ℕ, i < xs.length ∧ EnCelda i t ∧ 100 * acumulado xs i t = (p : ℝ) * xs.sum) ∧
  ∀ j : ℕ, j < xs.length → ∀ u : ℝ, EnCelda j u → u < t →
    100 * acumulado xs j u < (p : ℝ) * xs.sum

theorem cruce_unico {xs : List ℕ} {p : ℕ} {t u : ℝ}
    (ht : PrimerCruce xs p t) (hu : PrimerCruce xs p u) : t = u := by
  obtain ⟨_, ⟨i, hi, hit, et⟩, antes₁⟩ := ht
  obtain ⟨_, ⟨j, hj, hju, eu⟩, antes₂⟩ := hu
  exact le_antisymm (le_of_not_gt fun h => (antes₁ j hj u hju h).ne eu)
    (le_of_not_gt fun h => (antes₂ i hi t hit h).ne et)

/- El ejemplo solo requiere fracciones 3/6 y 4/6 dentro de una celda.
El certificado entero verifica el nivel exacto y el final de cada celda previa.
Se demuestra debajo que también cubre todos los tiempos entre esos extremos. -/
def Certificado (xs : List ℕ) (p n k : ℕ) : Prop :=
  0 < xs.sum ∧ n < xs.length ∧ 0 < xs.getD n 0 ∧ 0 < k ∧ k < 6 ∧
  100 * (6 * (xs.take n).sum + k * xs.getD n 0) = 6 * p * xs.sum ∧
  ∀ j ∈ List.range n, 100 * ((xs.take j).sum + xs.getD j 0) < p * xs.sum

theorem certificado_implica_cruce {xs : List ℕ} {p n k : ℕ}
    (h : Certificado xs p n k) : PrimerCruce xs p ((n : ℝ) + (k : ℝ) / 6) := by
  obtain ⟨hs, hn, hpos, hk, hk6, hnivel, hprev⟩ := h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk6' : (k : ℝ) < 6 := by exact_mod_cast hk6
  have hnivel' : (100 : ℝ) * (6 * ((xs.take n).sum : ℝ) +
      (k : ℝ) * (xs.getD n 0 : ℝ)) = 6 * (p : ℝ) * xs.sum := by exact_mod_cast hnivel
  have nivelExacto : 100 * acumulado xs n ((n : ℝ) + (k : ℝ) / 6) = (p : ℝ) * xs.sum := by
    unfold acumulado
    linarith only [hnivel']
  refine ⟨hs, ⟨n, hn, ⟨by linarith, by linarith⟩, nivelExacto⟩, ?_⟩
  intro j _ u hu hantes
  by_cases he : j = n
  · -- Dentro de la celda del cruce hay pendiente estrictamente positiva.
    subst j
    have hpos' : (0 : ℝ) < xs.getD n 0 := by exact_mod_cast hpos
    have paso := mul_lt_mul_of_pos_right (sub_lt_sub_right hantes (n : ℝ)) hpos'
    unfold acumulado at nivelExacto ⊢
    linarith only [paso, nivelExacto]
  · -- En cualquier celda anterior, incluso su extremo derecho queda por debajo.
    have hj : j < n := by
      by_contra hnuevo
      have hsig : n + 1 ≤ j := by omega
      have hsig' : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hsig
      linarith only [hsig', hu.1, hantes, hk6']
    have hfin : (100 : ℝ) * (((xs.take j).sum : ℝ) + (xs.getD j 0 : ℝ)) <
        (p : ℝ) * xs.sum := by exact_mod_cast hprev j (List.mem_range.mpr hj)
    have fraccion : u - (j : ℝ) ≤ 1 := by linarith only [hu.2]
    have cota := mul_le_mul_of_nonneg_right fraccion (Nat.cast_nonneg (α := ℝ) (xs.getD j 0))
    unfold acumulado
    linarith only [hfin, cota]

structure Tiempos where
  t05 : ℝ
  t25 : ℝ
  t50 : ℝ
  t75 : ℝ
  t95 : ℝ

noncomputable def comunes : Tiempos := ⟨3 / 2, 29 / 2, 53 / 3, 41 / 2, 47 / 2⟩

def TieneCruces (xs : List ℕ) (q : Tiempos) : Prop :=
  PrimerCruce xs 5 q.t05 ∧ PrimerCruce xs 25 q.t25 ∧ PrimerCruce xs 50 q.t50 ∧
  PrimerCruce xs 75 q.t75 ∧ PrimerCruce xs 95 q.t95

def CincoCertificados (xs : List ℕ) : Prop :=
  Certificado xs 5 1 3 ∧ Certificado xs 25 14 3 ∧ Certificado xs 50 17 4 ∧
  Certificado xs 75 20 3 ∧ Certificado xs 95 23 3

theorem cinco_cruces {xs : List ℕ} (h : CincoCertificados xs) : TieneCruces xs comunes := by
  obtain ⟨a, b, c, d, e⟩ := h
  have p05 := certificado_implica_cruce a
  have p25 := certificado_implica_cruce b
  have p50 := certificado_implica_cruce c
  have p75 := certificado_implica_cruce d
  have p95 := certificado_implica_cruce e
  norm_num [TieneCruces, comunes] at p05 p25 p50 p75 p95 ⊢
  exact ⟨p05, p25, p50, p75, p95⟩

theorem primeros_cruces : TieneCruces temprana comunes ∧ TieneCruces tardia comunes := by
  constructor
  · apply cinco_cruces
    unfold CincoCertificados Certificado
    decide +kernel
  · apply cinco_cruces
    unfold CincoCertificados Certificado
    decide +kernel

def Forma (q : Tiempos) : Prop :=
  let d := q.t95 - q.t05
  let izq := q.t25 - q.t05
  let der := q.t95 - q.t75
  0 < d ∧ 3 * der ≤ izq ∧ d ≤ 4 * (izq - der)

theorem forma_positiva :
    comunes.t95 - comunes.t05 = 22 ∧ comunes.t25 - comunes.t05 = 13 ∧
    comunes.t95 - comunes.t75 = 3 ∧ Forma comunes := by
  norm_num [comunes, Forma]

def PicoUnico (xs : List ℕ) (i : ℕ) : Prop :=
  i < xs.length ∧ ∀ j ∈ List.range xs.length, j ≠ i → xs.getD j 0 < xs.getD i 0

theorem maximos_unicos : PicoUnico temprana 5 ∧ PicoUnico tardia 21 := by
  unfold PicoUnico
  decide +kernel

/-- El primer momento se calcula en medias unidades para mantenerlo entero.
El centro temporal de una celda uniforme es i + 1/2. -/
def dobleMomento (xs : List ℕ) : ℕ :=
  ((List.range xs.length).map (fun i => (2 * i + 1) * xs.getD i 0)).sum

noncomputable def centroMasa (xs : List ℕ) : ℝ :=
  (dobleMomento xs : ℝ) / (2 * (xs.sum : ℝ))

theorem datos_iguales :
    temprana.sum = 200 ∧ tardia.sum = 200 ∧ temprana.length = 25 ∧ tardia.length = 25 ∧
    temprana.getD 5 0 = 20 ∧ tardia.getD 21 0 = 20 ∧
    dobleMomento temprana = 6304 ∧ dobleMomento tardia = 6304 := by
  decide +kernel

theorem centro_comun : centroMasa temprana = 394 / 25 ∧ centroMasa tardia = 394 / 25 := by
  obtain ⟨st, sl, _, _, _, _, mt, ml⟩ := datos_iguales
  norm_num [centroMasa, st, sl, mt, ml]

noncomputable def posicion (a b c : ℝ) : ℝ := (c - a) / (b - a)

def Tardio (a b c : ℝ) : Prop :=
  0 < b - a ∧ 7 / 10 ≤ posicion a b c ∧ posicion a b c ≤ 1

theorem posiciones_opuestas :
    EnCelda 5 (centro 5) ∧ EnCelda 21 (centro 21) ∧
    centro 5 = 11 / 2 ∧ centro 21 = 43 / 2 ∧
    posicion comunes.t05 comunes.t95 (centro 5) = 2 / 11 ∧
    posicion comunes.t05 comunes.t95 (centro 21) = 10 / 11 ∧
    ¬ Tardio comunes.t05 comunes.t95 (centro 5) ∧
    Tardio comunes.t05 comunes.t95 (centro 21) := by
  norm_num [Tardio, posicion, comunes, centro, EnCelda]

/-- Con errores separados de media unidad en los tres tiempos, las posiciones
quedan en bandas disjuntas y las decisiones se conservan. Se mantiene fija
la celda ganadora. No se supone que sus cuentas puedan cambiar sin límite. -/
theorem margen_medio :
    (∀ a b c : ℝ, |a - comunes.t05| ≤ 1 / 2 → |b - comunes.t95| ≤ 1 / 2 →
      |c - centro 5| ≤ 1 / 2 → 0 < b - a ∧
      3 / 22 ≤ posicion a b c ∧ posicion a b c ≤ 5 / 22 ∧ ¬ Tardio a b c) ∧
    (∀ a b c : ℝ, |a - comunes.t05| ≤ 1 / 2 → |b - comunes.t95| ≤ 1 / 2 →
      |c - centro 21| ≤ 1 / 2 →
      19 / 22 ≤ posicion a b c ∧ posicion a b c ≤ 21 / 22 ∧ Tardio a b c) := by
  constructor
  · intro a b c ha hb hc
    norm_num [comunes, centro, abs_le] at ha hb hc
    have hd : 0 < b - a := by linarith
    have hi : 3 / 22 ≤ posicion a b c := (le_div_iff₀ hd).mpr (by linarith)
    have hs : posicion a b c ≤ 5 / 22 := (div_le_iff₀ hd).mpr (by linarith)
    exact ⟨hd, hi, hs, fun h => by linarith only [hs, h.2.1]⟩
  · intro a b c ha hb hc
    norm_num [comunes, centro, abs_le] at ha hb hc
    have hd : 0 < b - a := by linarith
    have hi : 19 / 22 ≤ posicion a b c := (le_div_iff₀ hd).mpr (by linarith)
    have hs : posicion a b c ≤ 21 / 22 := (div_le_iff₀ hd).mpr (by linarith)
    exact ⟨hi, hs, hd, by linarith only [hi], by linarith only [hs]⟩

/-- Incluso con la mediana, el total, la longitud, la altura del pico y el
centro de masa, estos cuantiles interpolados no determinan la clasificación
de todas las series que satisfacen la forma y tienen un máximo único. -/
theorem sin_regla_universal :
    ¬ ∃ regla : Tiempos → ℕ → ℕ → ℕ → ℝ → Prop,
      ∀ (xs : List ℕ) (q : Tiempos) (i : ℕ),
        TieneCruces xs q → Forma q → PicoUnico xs i →
        (regla q xs.sum xs.length (xs.getD i 0) (centroMasa xs) ↔
          Tardio q.t05 q.t95 (centro i)) := by
  rintro ⟨regla, h⟩
  have ht := h temprana comunes 5 primeros_cruces.1 forma_positiva.2.2.2 maximos_unicos.1
  have hl := h tardia comunes 21 primeros_cruces.2 forma_positiva.2.2.2 maximos_unicos.2
  obtain ⟨st, sl, nt, nl, mt, ml, _, _⟩ := datos_iguales
  rw [st, nt, mt, centro_comun.1] at ht
  rw [sl, nl, ml, centro_comun.2] at hl
  obtain ⟨_, _, _, _, _, _, temprano, tarde⟩ := posiciones_opuestas
  exact temprano (ht.mp (hl.mpr tarde))

end Interpolado

#print axioms Interpolado.cruce_unico
#print axioms Interpolado.certificado_implica_cruce
#print axioms Interpolado.cinco_cruces
#print axioms Interpolado.primeros_cruces
#print axioms Interpolado.forma_positiva
#print axioms Interpolado.maximos_unicos
#print axioms Interpolado.datos_iguales
#print axioms Interpolado.centro_comun
#print axioms Interpolado.posiciones_opuestas
#print axioms Interpolado.margen_medio
#print axioms Interpolado.sin_regla_universal
