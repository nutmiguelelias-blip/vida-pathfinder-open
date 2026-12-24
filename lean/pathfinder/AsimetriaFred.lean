import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verificación formal `AsimetriaFred.lean` (`caja-L1`)

Formalización en Lean 4 (`v4.37.0-rc1`) con Mathlib de los seis teoremas
especificados en `material/especificacion_lean.md`.
-/

/-- 1. Si `0 < D`, `0 ≤ R`, `L + M + R = D`, `L ≥ 3 * R` y `4 * (L - R) ≥ D`,
entonces `L / D ≥ 1 / 4`. -/
theorem asimetria_cuantiles_cota_fracciones
    (L M R D : ℝ)
    (hD : 0 < D) (hR : 0 ≤ R) (_hsum : L + M + R = D)
    (_hLR : L ≥ 3 * R) (hasym : 4 * (L - R) ≥ D) :
    L / D ≥ (1 : ℝ) / 4 := by
  rw [ge_iff_le, div_le_div_iff₀ (by norm_num) hD]
  linarith

/-- Densidad positiva por tramos en espacio plano (sin compacidad > 1),
unimodal con pico global en `tp = 19 / 2` e integral total `20` en `[0, 12]`. -/
noncomputable def pulsoOrdinario (t : ℝ) : ℝ :=
  if t ≤ 2 then (1 : ℝ) / 2
  else if t ≤ 6 then 1
  else if t ≤ 9 then (5 : ℝ) / 3
  else if t ≤ 10 then 5
  else if t ≤ 11 then 4
  else 1

private lemma pulsoOrdinario_pos (t : ℝ) : 0 < pulsoOrdinario t := by
  unfold pulsoOrdinario
  split_ifs <;> norm_num

private lemma pulsoOrdinario_peak : pulsoOrdinario ((19 : ℝ) / 2) = 5 := by
  unfold pulsoOrdinario
  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_left (by norm_num)]

private lemma pulsoOrdinario_le_peak (t : ℝ) :
    pulsoOrdinario t ≤ pulsoOrdinario ((19 : ℝ) / 2) := by
  rw [pulsoOrdinario_peak]
  unfold pulsoOrdinario
  split_ifs <;> norm_num

private lemma integral_const_on_Ioc {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Ioc a b, pulsoOrdinario x = c) :
    ∫ x in a..b, pulsoOrdinario x = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const, smul_eq_mul]

private lemma intervalIntegrable_of_const_on_Ioc {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Ioc a b, pulsoOrdinario x = c) :
    IntervalIntegrable pulsoOrdinario MeasureTheory.volume a b := by
  refine (intervalIntegrable_const (c := c)).congr ?_
  intro x hx
  rw [Set.uIoc_of_le hab] at hx
  exact (h x hx).symm

/-- 2. Construcción explícita de cuatro tiempos `t05 < t25 < t75 < t95`, pico
`tp` y una densidad positiva por tramos en espacio plano que cumple la asimetría
y realiza exactamente los cuantiles acumulados 5%, 25%, 75% y 95% en `[t0, t1]`. -/
theorem pulso_ordinario_cumple_asimetria :
    ∃ (t0 t05 t25 t75 t95 t1 tp : ℝ) (f : ℝ → ℝ),
      let L := t25 - t05
      let R := t95 - t75
      let D := t95 - t05
      t0 < t05 ∧ t05 < t25 ∧ t25 < t75 ∧ t75 < t95 ∧ t95 < t1 ∧
      t25 < tp ∧ tp < t75 ∧
      L ≥ 3 * R ∧
      4 * (L - R) ≥ D ∧
      (7 * D ≤ 10 * (tp - t05) ∧ tp - t05 ≤ D) ∧
      (∀ t ∈ Set.Icc t0 t1, 0 < f t) ∧
      (∀ t : ℝ, f t ≤ f tp) ∧
      IntervalIntegrable f MeasureTheory.volume t0 t1 ∧
      0 < (∫ x in t0..t1, f x) ∧
      (∫ x in t0..t05, f x) / (∫ x in t0..t1, f x) = (5 : ℝ) / 100 ∧
      (∫ x in t0..t25, f x) / (∫ x in t0..t1, f x) = (25 : ℝ) / 100 ∧
      (∫ x in t0..t75, f x) / (∫ x in t0..t1, f x) = (75 : ℝ) / 100 ∧
      (∫ x in t0..t95, f x) / (∫ x in t0..t1, f x) = (95 : ℝ) / 100 := by
  have h1 : ∀ x ∈ Set.Ioc (0 : ℝ) 2, pulsoOrdinario x = (1 : ℝ) / 2 := by
    intro x hx
    unfold pulsoOrdinario
    rw [ite_eq_left hx.2]
  have h2 : ∀ x ∈ Set.Ioc (2 : ℝ) 6, pulsoOrdinario x = 1 := by
    intro x hx
    unfold pulsoOrdinario
    rw [ite_eq_right (by linarith [hx.1]), ite_eq_left hx.2]
  have h3 : ∀ x ∈ Set.Ioc (6 : ℝ) 9, pulsoOrdinario x = (5 : ℝ) / 3 := by
    intro x hx
    unfold pulsoOrdinario
    rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.1]), ite_eq_left hx.2]
  have h4 : ∀ x ∈ Set.Ioc (9 : ℝ) 10, pulsoOrdinario x = 5 := by
    intro x hx
    unfold pulsoOrdinario
    rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.1]),
      ite_eq_right (by linarith [hx.1]), ite_eq_left hx.2]
  have h5 : ∀ x ∈ Set.Ioc (10 : ℝ) 11, pulsoOrdinario x = 4 := by
    intro x hx
    unfold pulsoOrdinario
    rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.1]),
      ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.1]), ite_eq_left hx.2]
  have h6 : ∀ x ∈ Set.Ioc (11 : ℝ) 12, pulsoOrdinario x = 1 := by
    intro x hx
    unfold pulsoOrdinario
    rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.1]),
      ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.1]),
      ite_eq_right (by linarith [hx.1])]
  have hint0_2 : IntervalIntegrable pulsoOrdinario MeasureTheory.volume 0 2 :=
    intervalIntegrable_of_const_on_Ioc (by norm_num) h1
  have hint2_6 : IntervalIntegrable pulsoOrdinario MeasureTheory.volume 2 6 :=
    intervalIntegrable_of_const_on_Ioc (by norm_num) h2
  have hint6_9 : IntervalIntegrable pulsoOrdinario MeasureTheory.volume 6 9 :=
    intervalIntegrable_of_const_on_Ioc (by norm_num) h3
  have hint9_10 : IntervalIntegrable pulsoOrdinario MeasureTheory.volume 9 10 :=
    intervalIntegrable_of_const_on_Ioc (by norm_num) h4
  have hint10_11 : IntervalIntegrable pulsoOrdinario MeasureTheory.volume 10 11 :=
    intervalIntegrable_of_const_on_Ioc (by norm_num) h5
  have hint11_12 : IntervalIntegrable pulsoOrdinario MeasureTheory.volume 11 12 :=
    intervalIntegrable_of_const_on_Ioc (by norm_num) h6
  have hint0_6 : IntervalIntegrable pulsoOrdinario MeasureTheory.volume 0 6 :=
    hint0_2.trans hint2_6
  have hint0_9 : IntervalIntegrable pulsoOrdinario MeasureTheory.volume 0 9 :=
    hint0_6.trans hint6_9
  have hint0_10 : IntervalIntegrable pulsoOrdinario MeasureTheory.volume 0 10 :=
    hint0_9.trans hint9_10
  have hint0_11 : IntervalIntegrable pulsoOrdinario MeasureTheory.volume 0 11 :=
    hint0_10.trans hint10_11
  have hint0_12 : IntervalIntegrable pulsoOrdinario MeasureTheory.volume 0 12 :=
    hint0_11.trans hint11_12
  have hI0_2 : ∫ x in (0 : ℝ)..2, pulsoOrdinario x = 1 := by
    rw [integral_const_on_Ioc (by norm_num) h1]; norm_num
  have hI2_6 : ∫ x in (2 : ℝ)..6, pulsoOrdinario x = 4 := by
    rw [integral_const_on_Ioc (by norm_num) h2]; norm_num
  have hI6_9 : ∫ x in (6 : ℝ)..9, pulsoOrdinario x = 5 := by
    rw [integral_const_on_Ioc (by norm_num) h3]; norm_num
  have hI9_10 : ∫ x in (9 : ℝ)..10, pulsoOrdinario x = 5 := by
    rw [integral_const_on_Ioc (by norm_num) h4]; norm_num
  have hI10_11 : ∫ x in (10 : ℝ)..11, pulsoOrdinario x = 4 := by
    rw [integral_const_on_Ioc (by norm_num) h5]; norm_num
  have hI11_12 : ∫ x in (11 : ℝ)..12, pulsoOrdinario x = 1 := by
    rw [integral_const_on_Ioc (by norm_num) h6]; norm_num
  have hI0_6 : ∫ x in (0 : ℝ)..6, pulsoOrdinario x = 5 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0_2 hint2_6, hI0_2, hI2_6]
    norm_num
  have hI0_9 : ∫ x in (0 : ℝ)..9, pulsoOrdinario x = 10 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0_6 hint6_9, hI0_6, hI6_9]
    norm_num
  have hI0_10 : ∫ x in (0 : ℝ)..10, pulsoOrdinario x = 15 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0_9 hint9_10, hI0_9, hI9_10]
    norm_num
  have hI0_11 : ∫ x in (0 : ℝ)..11, pulsoOrdinario x = 19 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0_10 hint10_11, hI0_10, hI10_11]
    norm_num
  have hI0_12 : ∫ x in (0 : ℝ)..12, pulsoOrdinario x = 20 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0_11 hint11_12, hI0_11, hI11_12]
    norm_num
  refine ⟨0, 2, 6, 10, 11, 12, (19 : ℝ) / 2, pulsoOrdinario, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    fun t _ => pulsoOrdinario_pos t, pulsoOrdinario_le_peak, hint0_12,
    by rw [hI0_12]; norm_num,
    by rw [hI0_2, hI0_12]; norm_num,
    by rw [hI0_6, hI0_12]; norm_num,
    by rw [hI0_10, hI0_12]; norm_num,
    by rw [hI0_11, hI0_12]; norm_num⟩

/-- 3. Invariancia de `L`, `R`, `D`, la condición de asimetría y la fracción
de posición del pico bajo retardo temporal `t' x = x + τ`, e invariancia de los
cuantiles acumulados bajo reescalado positivo `k > 0` de la señal y traslación
temporal del dominio de integración. -/
theorem invariancia_afines_reloj_retardo
    (τ k t05 t25 t75 t95 tp t0 tx t1 : ℝ)
    (hk : 0 < k) (_ht : t05 < t95) (f : ℝ → ℝ) :
    let t' : ℝ → ℝ := fun x => x + τ
    let L := t25 - t05
    let R := t95 - t75
    let D := t95 - t05
    let L' := t' t25 - t' t05
    let R' := t' t95 - t' t75
    let D' := t' t95 - t' t05
    L' = L ∧
    R' = R ∧
    D' = D ∧
    ((L' ≥ 3 * R' ∧ 4 * (L' - R') ≥ D') ↔ (L ≥ 3 * R ∧ 4 * (L - R) ≥ D)) ∧
    (t' tp - t' t05) / (t' t95 - t' t05) = (tp - t05) / (t95 - t05) ∧
    (∫ x in t0..tx, k * f x) / (∫ x in t0..t1, k * f x) =
      (∫ x in t0..tx, f x) / (∫ x in t0..t1, f x) ∧
    (∫ x in (t' t0)..(t' tx), f (x - τ)) / (∫ x in (t' t0)..(t' t1), f (x - τ)) =
      (∫ x in t0..tx, f x) / (∫ x in t0..t1, f x) := by
  dsimp only
  have hL : t25 + τ - (t05 + τ) = t25 - t05 := by ring
  have hR : t95 + τ - (t75 + τ) = t95 - t75 := by ring
  have hD : t95 + τ - (t05 + τ) = t95 - t05 := by ring
  have htp : tp + τ - (t05 + τ) = tp - t05 := by ring
  refine ⟨hL, hR, hD, ?_, ?_, ?_, ?_⟩
  · rw [hL, hR, hD]
  · rw [htp, hD]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      mul_div_mul_left _ _ hk.ne']
  · rw [intervalIntegral.integral_comp_sub_right f τ,
      intervalIntegral.integral_comp_sub_right f τ]
    have h0 : t0 + τ - τ = t0 := by ring
    have hx : tx + τ - τ = tx := by ring
    have h1 : t1 + τ - τ = t1 := by ring
    rw [h0, hx, h1]

/-- 4. Imposibilidad constructiva (sin usar ningún axioma): si dos historias
`h1, h2` comparten el mismo observable exterior `obs h1 = obs h2` pero difieren
en una propiedad interior `P`, ningún clasificador `clf : β → Bool` ni ningún
clasificador `clfN : (Fin N → γ) → Bool` sobre `N` satélites que solo lean
funciones de `obs` puede decidir `P`. -/
theorem transferencia_perfil_no_identifica_interior
    {α β γ : Type*} (h1 h2 : α) (obs : α → β) (P : α → Prop)
    (hobs : obs h1 = obs h2) (hP1 : P h1) (hP2 : ¬ P h2) :
    (¬ ∃ clf : β → Bool, ∀ x, clf (obs x) = true ↔ P x) ∧
    (∀ (N : Nat) (sat : Fin N → β → γ),
      ¬ ∃ clfN : (Fin N → γ) → Bool, ∀ x, clfN (fun i => sat i (obs x)) = true ↔ P x) := by
  constructor
  · rintro ⟨clf, hclf⟩
    exact hP2 ((hclf h2).mp (hobs ▸ (hclf h1).mpr hP1))
  · intro N sat
    rintro ⟨clfN, hclfN⟩
    have hsat : (fun i : Fin N => sat i (obs h1)) = (fun i : Fin N => sat i (obs h2)) :=
      congrArg (fun b => fun i : Fin N => sat i b) hobs
    exact hP2 ((hclfN h2).mp (hsat ▸ (hclfN h1).mpr hP1))

/-- 5. No superar un umbral de detección `F_lim > 0` es compatible con un flujo
estrictamente positivo `0 < F ≤ F_lim`. -/
theorem no_deteccion_umbral_no_implica_flujo_cero
    (F_lim : ℝ) (hlim : 0 < F_lim) :
    ∃ F : ℝ, 0 < F ∧ F ≤ F_lim :=
  ⟨F_lim / 2, by linarith, by linarith⟩

/-- 6. Cota bilateral de la tasa al corregir por cobertura incompleta:
con `0 < n_med ≤ n_tot`, `a ≤ n_med` y `n_falt = n_tot - n_med`, se cumple
`a / n_tot ≤ a / n_med ≤ (a + n_falt) / n_tot`. -/
theorem denominador_cobertura_acota_tasa
    (a n_med n_tot : ℕ)
    (hpos : 0 < n_med) (hle : n_med ≤ n_tot) (ha : a ≤ n_med) :
    let n_falt := n_tot - n_med
    (a : ℝ) / n_tot ≤ (a : ℝ) / n_med ∧
    (a : ℝ) / n_med ≤ ((a + n_falt : ℕ) : ℝ) / n_tot := by
  dsimp only
  have hmed_pos : (0 : ℝ) < (n_med : ℝ) := Nat.cast_pos.mpr hpos
  have hmed_le_tot : (n_med : ℝ) ≤ (n_tot : ℝ) := Nat.cast_le.mpr hle
  have htot_pos : (0 : ℝ) < (n_tot : ℝ) := lt_of_lt_of_le hmed_pos hmed_le_tot
  have ha_le : (a : ℝ) ≤ (n_med : ℝ) := Nat.cast_le.mpr ha
  constructor
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg a) hmed_pos hmed_le_tot
  · rw [div_le_div_iff₀ hmed_pos htot_pos]
    rw [Nat.cast_add, Nat.cast_sub hle]
    nlinarith

#print axioms asimetria_cuantiles_cota_fracciones
#print axioms pulso_ordinario_cumple_asimetria
#print axioms invariancia_afines_reloj_retardo
#print axioms transferencia_perfil_no_identifica_interior
#print axioms no_deteccion_umbral_no_implica_flujo_cero
#print axioms denominador_cobertura_acota_tasa
