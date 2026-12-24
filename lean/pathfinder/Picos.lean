import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Posición temporal del pico. Se usan tiempos reales a = t05, b = t95 y c = centro
del pico. El umbral incluye sus dos extremos. La segunda parte construye dos
series sintéticas de cuentas sobre centros de intervalos equiespaciados.
-/

namespace Picos

noncomputable def posicion (a b c : ℝ) : ℝ := (c - a) / (b - a)

def Tardio (a b c : ℝ) : Prop :=
  0 < b - a ∧ 7 / 10 ≤ posicion a b c ∧ posicion a b c ≤ 1

/-- Un único cambio de reloj t ↦ k t + s conserva la duración positiva y P.
Con k = 1 es una traslación y con s = 0 es un cambio de unidad. -/
theorem reloj_afin (a b c k s : ℝ) (hd : 0 < b - a) (hk : 0 < k) :
    0 < (k * b + s) - (k * a + s) ∧
    posicion (k * a + s) (k * b + s) (k * c + s) = posicion a b c := by
  have diferencia (x : ℝ) : (k * x + s) - (k * a + s) = k * (x - a) := by ring
  unfold posicion
  rw [diferencia b, diferencia c]
  exact ⟨mul_pos hk hd, mul_div_mul_left _ _ hk.ne'⟩

theorem criterio_invariante (a b c k s : ℝ) (hd : 0 < b - a) (hk : 0 < k) :
    Tardio (k * a + s) (k * b + s) (k * c + s) ↔ Tardio a b c := by
  obtain ⟨hd', hp⟩ := reloj_afin a b c k s hd hk
  simp only [Tardio, hp, hd', hd, true_and]

/-- Al multiplicar por la duración positiva se obtienen dos desigualdades
lineales. El extremo superior se reduce a c ≤ b porque a se cancela. -/
theorem criterio_lineal (a b c : ℝ) :
    Tardio a b c ↔ 0 < b - a ∧ 3 * a + 7 * b ≤ 10 * c ∧ c ≤ b := by
  unfold Tardio posicion
  constructor
  · rintro ⟨hd, hi, hs⟩
    exact ⟨hd, by linarith [(le_div_iff₀ hd).mp hi], by linarith [(div_le_iff₀ hd).mp hs]⟩
  · rintro ⟨hd, hi, hs⟩
    exact ⟨hd, (le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩

/-- Se admiten todas las combinaciones de errores dentro de las tres cotas.
Esto es una garantía determinista y no requiere una distribución de errores. -/
def SiempreTardio (a b c ea eb ec : ℝ) : Prop :=
  ∀ a' b' c' : ℝ, |a' - a| ≤ ea → |b' - b| ≤ eb → |c' - c| ≤ ec → Tardio a' b' c'

/-- Márgenes exactos para conservar la clasificación tardía en toda la caja.
Los radios ea, eb y ec corresponden a t05, t95 y el centro, respectivamente. -/
theorem margen_exacto (a b c ea eb ec : ℝ) (ha : 0 ≤ ea) (hb : 0 ≤ eb) (hc : 0 ≤ ec) :
    SiempreTardio a b c ea eb ec ↔
      ea + eb < b - a ∧
      3 * ea + 7 * eb + 10 * ec ≤ 10 * c - 3 * a - 7 * b ∧
      eb + ec ≤ b - c := by
  constructor
  · intro h
    -- Estas dos esquinas alcanzan los peores casos de las tres desigualdades.
    have h₁ := (criterio_lineal _ _ _).mp (h (a + ea) (b - eb) (c + ec)
      (by simp [abs_of_nonneg ha]) (by simp [abs_of_nonneg hb]) (by simp [abs_of_nonneg hc]))
    have h₂ := (criterio_lineal _ _ _).mp (h (a + ea) (b + eb) (c - ec)
      (by simp [abs_of_nonneg ha]) (by simp [abs_of_nonneg hb]) (by simp [abs_of_nonneg hc]))
    exact ⟨by linarith [h₁.1], by linarith [h₂.2.1], by linarith [h₁.2.2]⟩
  · rintro ⟨hd, hi, hs⟩ a' b' c' da db dc
    obtain ⟨_, amax⟩ := abs_le.mp da
    obtain ⟨bmin, bmax⟩ := abs_le.mp db
    obtain ⟨cmin, cmax⟩ := abs_le.mp dc
    apply (criterio_lineal a' b' c').mpr
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Si ni la combinación más favorable llega al 70 %, se descarta la
clasificación tardía en todas las combinaciones admisibles de los tres tiempos. -/
theorem bajo_umbral (a b c ea eb ec : ℝ)
    (h : 10 * c + 3 * ea + 7 * eb + 10 * ec < 3 * a + 7 * b)
    (a' b' c' : ℝ) (da : |a' - a| ≤ ea) (db : |b' - b| ≤ eb) (dc : |c' - c| ≤ ec) :
    ¬ Tardio a' b' c' := by
  intro ht
  linarith [(abs_le.mp da).1, (abs_le.mp db).1, (abs_le.mp dc).2,
    ((criterio_lineal _ _ _).mp ht).2.1]

/-! ## Dos series con el mismo resumen y distinta clasificación -/

structure Cuantiles where
  t05 : ℕ
  t25 : ℕ
  t75 : ℕ
  t95 : ℕ
  deriving DecidableEq

/-- Primer índice i, contando desde cero, donde la suma hasta i inclusive
alcanza al menos el p por ciento del total. La serie sin señal queda indefinida. -/
def cruce (xs : List ℕ) (p : ℕ) : Option ℕ :=
  if xs.sum = 0 then none
  else (List.range xs.length).find? fun i =>
    decide (p * xs.sum ≤ 100 * (xs.take (i + 1)).sum)

def resumen (xs : List ℕ) : Option Cuantiles := do
  let a ← cruce xs 5
  let u ← cruce xs 25
  let v ← cruce xs 75
  let b ← cruce xs 95
  return ⟨a, u, v, b⟩

def Forma (q : Cuantiles) : Prop :=
  let d := (q.t95 : ℝ) - q.t05
  let izq := (q.t25 : ℝ) - q.t05
  let der := (q.t95 : ℝ) - q.t75
  0 < d ∧ 3 * der ≤ izq ∧ d ≤ 4 * (izq - der)

/-- Se exige un único máximo estricto sobre todos los centros de la serie. -/
def PicoUnico (xs : List ℕ) (i : ℕ) : Prop :=
  i < xs.length ∧ ∀ j ∈ List.range xs.length, j ≠ i → xs.getD j 0 < xs.getD i 0

-- Solo se intercambian las cuentas de los centros 2 y 8.
def temprana : List ℕ := [6, 1, 16, 1, 7, 10, 10, 10, 12, 13, 14]
def tardia   : List ℕ := [6, 1, 12, 1, 7, 10, 10, 10, 16, 13, 14]
def comunes : Cuantiles := ⟨0, 4, 9, 10⟩

theorem mismos_cuantiles :
    resumen temprana = some comunes ∧ resumen tardia = some comunes := by
  decide +kernel

theorem forma_positiva : Forma comunes := by
  norm_num [Forma, comunes]

theorem maximos_unicos : PicoUnico temprana 2 ∧ PicoUnico tardia 8 := by
  unfold PicoUnico
  decide +kernel

theorem mismos_datos_extra :
    temprana.sum = 100 ∧ tardia.sum = 100 ∧
    temprana.length = 11 ∧ tardia.length = 11 ∧
    temprana.getD 2 0 = 16 ∧ tardia.getD 8 0 = 16 := by
  decide +kernel

theorem posiciones_opuestas :
    posicion comunes.t05 comunes.t95 2 = 2 / 10 ∧
    posicion comunes.t05 comunes.t95 8 = 8 / 10 ∧
    ¬ Tardio comunes.t05 comunes.t95 2 ∧ Tardio comunes.t05 comunes.t95 8 := by
  norm_num [Tardio, posicion, comunes]

/-- En estos ejemplos, con los índices de los máximos ya determinados, un
error de hasta medio intervalo por tiempo mantiene las decisiones opuestas.
Para el segundo ejemplo ese radio común es exactamente el mayor admisible. -/
theorem ejemplos_con_error :
    (∀ e : ℝ, 0 ≤ e → (SiempreTardio 0 10 8 e e e ↔ e ≤ 1 / 2)) ∧
    (∀ a b c : ℝ, |a - 0| ≤ 1 / 2 → |b - 10| ≤ 1 / 2 → |c - 2| ≤ 1 / 2 →
      ¬ Tardio a b c) := by
  constructor
  · intro e he
    rw [margen_exacto _ _ _ _ _ _ he he he]
    constructor
    · rintro ⟨_, hi, _⟩
      linarith
    · intro hi
      exact ⟨by linarith, by linarith, by linarith⟩
  · exact bajo_umbral 0 10 2 (1 / 2) (1 / 2) (1 / 2) (by norm_num)

/-- Ni siquiera con total, longitud y altura máxima además de los cuatro
cuantiles hay una regla universal para reconocer el pico tardío de estas series.
El resultado se restringe a cruces discretos y al máximo de cuentas por centro. -/
theorem sin_regla_universal :
    ¬ ∃ regla : Cuantiles → ℕ → ℕ → ℕ → Prop,
      ∀ (xs : List ℕ) (q : Cuantiles) (i : ℕ),
        resumen xs = some q → Forma q → PicoUnico xs i →
        (regla q xs.sum xs.length (xs.getD i 0) ↔ Tardio q.t05 q.t95 i) := by
  rintro ⟨regla, h⟩
  have ht := h temprana comunes 2 mismos_cuantiles.1 forma_positiva maximos_unicos.1
  have hl := h tardia comunes 8 mismos_cuantiles.2 forma_positiva maximos_unicos.2
  obtain ⟨st, sl, nt, nl, mt, ml⟩ := mismos_datos_extra
  rw [st, nt, mt] at ht
  rw [sl, nl, ml] at hl
  norm_num only [Nat.cast_ofNat] at ht hl
  exact posiciones_opuestas.2.2.1 (ht.mp (hl.mpr posiciones_opuestas.2.2.2))

theorem cuatro_cuantiles_insuficientes :
    ¬ ∃ regla : Cuantiles → Prop,
      ∀ (xs : List ℕ) (q : Cuantiles) (i : ℕ),
        resumen xs = some q → Forma q → PicoUnico xs i →
        (regla q ↔ Tardio q.t05 q.t95 i) := by
  rintro ⟨regla, h⟩
  exact sin_regla_universal ⟨fun q _ _ _ => regla q, h⟩

end Picos

#print axioms Picos.reloj_afin
#print axioms Picos.criterio_invariante
#print axioms Picos.criterio_lineal
#print axioms Picos.margen_exacto
#print axioms Picos.bajo_umbral
#print axioms Picos.mismos_cuantiles
#print axioms Picos.forma_positiva
#print axioms Picos.maximos_unicos
#print axioms Picos.mismos_datos_extra
#print axioms Picos.posiciones_opuestas
#print axioms Picos.ejemplos_con_error
#print axioms Picos.sin_regla_universal
#print axioms Picos.cuatro_cuantiles_insuficientes
