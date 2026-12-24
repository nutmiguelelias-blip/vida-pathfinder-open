import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frontera causal y compacidad (`FronteraCausal.lean`)

Formalización y demostración de tres familias de proposiciones sobre:
1. Área de Kerr, teorema de Hawking y asimetría temporal (en unidades `G = c = 1`).
2. Compacidad orbital, contacto y flecha de frecuencia (chirp vs anti-chirp).
3. Duración causal, visibilidad y obstrucción de eco.
-/

/-! ## Familia 1 · Área de Kerr, teorema de Hawking y asimetría temporal -/

noncomputable def area_kerr (M χ : ℝ) : ℝ :=
  8 * Real.pi * M ^ 2 * (1 + Real.sqrt (1 - χ ^ 2))

noncomputable def rho_frontera (M1 M2 Mf : ℝ) : ℝ :=
  2 * (M1 ^ 2 + M2 ^ 2) / Mf ^ 2 - 1

noncomputable def eta_rad (M1 M2 Mf : ℝ) : ℝ :=
  1 - Mf / (M1 + M2)

noncomputable def eta_max_hawking (M1 M2 : ℝ) : ℝ :=
  1 - Real.sqrt (M1 ^ 2 + M2 ^ 2) / (M1 + M2)

/-- 1. Positividad estricta del área de Kerr para masa positiva y espín subextremal. -/
theorem area_kerr_pos (M χ : ℝ) (hM : 0 < M) (_hχ : χ ^ 2 ≤ 1) :
    0 < area_kerr M χ := by
  unfold area_kerr
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 ≤ Real.sqrt (1 - χ ^ 2) := Real.sqrt_nonneg _
  have hfac : 0 < 1 + Real.sqrt (1 - χ ^ 2) := by linarith
  positivity

/-- 2. El área de Kerr nunca excede el área de Schwarzschild `16 π M²`, con desigualdad
estricta cuando `0 < M` y `χ ≠ 0`. -/
theorem area_kerr_le_schwarzschild (M χ : ℝ) (_hM : 0 ≤ M) (hχ : χ ^ 2 ≤ 1) :
    area_kerr M χ ≤ 16 * Real.pi * M ^ 2 ∧
    (0 < M → χ ≠ 0 → area_kerr M χ < 16 * Real.pi * M ^ 2) := by
  constructor
  · unfold area_kerr
    have hsq : Real.sqrt (1 - χ ^ 2) ≤ 1 := by
      calc
        Real.sqrt (1 - χ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := Real.sqrt_one
    have hcoef : 0 ≤ 8 * Real.pi * M ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    nlinarith
  · intro hMpos hχne
    unfold area_kerr
    have hχ2pos : 0 < χ ^ 2 := sq_pos_of_ne_zero hχne
    have hrad_nn : 0 ≤ 1 - χ ^ 2 := by linarith
    have hsq : Real.sqrt (1 - χ ^ 2) < 1 := by
      calc
        Real.sqrt (1 - χ ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt hrad_nn (by linarith)
        _ = 1 := Real.sqrt_one
    have hcoef : 0 < 8 * Real.pi * M ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    nlinarith

/-- 3. Criterio suficiente basado en la cota de Schwarzschild inicial para crecimiento
estricto del área total de horizontes. -/
theorem criterio_area_suficiente (M1 M2 Mf χ1 χ2 χf : ℝ)
    (hM1 : 0 < M1) (hM2 : 0 < M2) (_hMf : 0 < Mf)
    (hχ1 : χ1 ^ 2 ≤ 1) (hχ2 : χ2 ^ 2 ≤ 1) (_hχf : χf ^ 2 ≤ 1)
    (hcrit : 16 * Real.pi * (M1 ^ 2 + M2 ^ 2) < area_kerr Mf χf) :
    area_kerr M1 χ1 + area_kerr M2 χ2 < area_kerr Mf χf := by
  have h1 : area_kerr M1 χ1 ≤ 16 * Real.pi * M1 ^ 2 :=
    (area_kerr_le_schwarzschild M1 χ1 (le_of_lt hM1) hχ1).1
  have h2 : area_kerr M2 χ2 ≤ 16 * Real.pi * M2 ^ 2 :=
    (area_kerr_le_schwarzschild M2 χ2 (le_of_lt hM2) hχ2).1
  linarith

/-- 4. Criterio de espín crítico expresado mediante `rho_frontera`. -/
theorem criterio_spin_critico (M1 M2 Mf χf : ℝ)
    (_hM1 : 0 < M1) (_hM2 : 0 < M2) (hMf : 0 < Mf) (_hχf : χf ^ 2 ≤ 1) :
    (rho_frontera M1 M2 Mf < 0 →
      16 * Real.pi * (M1 ^ 2 + M2 ^ 2) < area_kerr Mf χf) ∧
    (0 ≤ rho_frontera M1 M2 Mf →
      rho_frontera M1 M2 Mf < 1 →
      χf ^ 2 < 1 - (rho_frontera M1 M2 Mf) ^ 2 →
      16 * Real.pi * (M1 ^ 2 + M2 ^ 2) < area_kerr Mf χf) := by
  have hkey : rho_frontera M1 M2 Mf < Real.sqrt (1 - χf ^ 2) →
      16 * Real.pi * (M1 ^ 2 + M2 ^ 2) < area_kerr Mf χf := by
    intro hlt
    unfold rho_frontera at hlt
    unfold area_kerr
    have hMf2_pos : 0 < Mf ^ 2 := sq_pos_of_pos hMf
    have hMf2_ne : Mf ^ 2 ≠ 0 := ne_of_gt hMf2_pos
    have hcoef_pos : 0 < 8 * Real.pi * Mf ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hstep : 2 * (M1 ^ 2 + M2 ^ 2) / Mf ^ 2 < 1 + Real.sqrt (1 - χf ^ 2) := by
      linarith
    have hmul :
        8 * Real.pi * Mf ^ 2 * (2 * (M1 ^ 2 + M2 ^ 2) / Mf ^ 2) <
        8 * Real.pi * Mf ^ 2 * (1 + Real.sqrt (1 - χf ^ 2)) :=
      mul_lt_mul_of_pos_left hstep hcoef_pos
    have hid :
        8 * Real.pi * Mf ^ 2 * (2 * (M1 ^ 2 + M2 ^ 2) / Mf ^ 2) =
        16 * Real.pi * (M1 ^ 2 + M2 ^ 2) := by
      field_simp [hMf2_ne]
      ring
    linarith
  constructor
  · intro hneg
    have hsqrt_nn : 0 ≤ Real.sqrt (1 - χf ^ 2) := Real.sqrt_nonneg _
    exact hkey (lt_of_lt_of_le hneg hsqrt_nn)
  · intro hnn _hlt1 hspin
    have hsq_lt : (rho_frontera M1 M2 Mf) ^ 2 < 1 - χf ^ 2 := by linarith
    have hsqrt_lt :
        Real.sqrt ((rho_frontera M1 M2 Mf) ^ 2) < Real.sqrt (1 - χf ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rw [Real.sqrt_sq hnn] at hsqrt_lt
    exact hkey hsqrt_lt

/-- 5a. Techo de eficiencia radiativa de Hawking bajo `M1² + M2² ≤ Mf²`. -/
theorem techo_eficiencia_hawking (M1 M2 Mf : ℝ)
    (hM1 : 0 < M1) (hM2 : 0 < M2) (hMf : 0 < Mf)
    (hmass : M1 ^ 2 + M2 ^ 2 ≤ Mf ^ 2) :
    eta_rad M1 M2 Mf ≤ eta_max_hawking M1 M2 ∧
    eta_max_hawking M1 M2 ≤ 1 - 1 / Real.sqrt 2 := by
  have hsum : 0 < M1 + M2 := by linarith
  constructor
  · unfold eta_rad eta_max_hawking
    have hsqrt_le : Real.sqrt (M1 ^ 2 + M2 ^ 2) ≤ Mf := by
      calc
        Real.sqrt (M1 ^ 2 + M2 ^ 2) ≤ Real.sqrt (Mf ^ 2) := Real.sqrt_le_sqrt hmass
        _ = Mf := Real.sqrt_sq (le_of_lt hMf)
    have hdiv : Real.sqrt (M1 ^ 2 + M2 ^ 2) / (M1 + M2) ≤ Mf / (M1 + M2) :=
      div_le_div_of_nonneg_right hsqrt_le (le_of_lt hsum)
    linarith
  · unfold eta_max_hawking
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hdiv : 1 / Real.sqrt 2 ≤ Real.sqrt (M1 ^ 2 + M2 ^ 2) / (M1 + M2) := by
      rw [div_le_div_iff₀ hsqrt2_pos hsum]
      have hsq_ineq : (M1 + M2) ^ 2 ≤ (M1 ^ 2 + M2 ^ 2) * 2 := by
        nlinarith [sq_nonneg (M1 - M2)]
      have hmul_sqrt :
          Real.sqrt (M1 ^ 2 + M2 ^ 2) * Real.sqrt 2 =
          Real.sqrt ((M1 ^ 2 + M2 ^ 2) * 2) := by
        rw [← Real.sqrt_mul (by positivity)]
      calc
        1 * (M1 + M2) = M1 + M2 := one_mul _
        _ = Real.sqrt ((M1 + M2) ^ 2) := (Real.sqrt_sq (le_of_lt hsum)).symm
        _ ≤ Real.sqrt ((M1 ^ 2 + M2 ^ 2) * 2) := Real.sqrt_le_sqrt hsq_ineq
        _ = Real.sqrt (M1 ^ 2 + M2 ^ 2) * Real.sqrt 2 := hmul_sqrt.symm
    linarith

/-- 5b. Asimetría temporal del área: si el área crece estrictamente, su inversión temporal
decrece estrictamente (y viola la monotonía no decreciente `A_ini' ≤ A_fin'`). -/
theorem asimetria_temporal_area (A_ini A_fin : ℝ) (h : A_ini < A_fin) :
    let A_ini' := A_fin
    let A_fin' := A_ini
    A_fin' < A_ini' ∧ ¬ (A_ini' ≤ A_fin') :=
  ⟨h, not_le_of_gt h⟩

/-! ## Familia 2 · Compacidad orbital, contacto y flecha de frecuencia (chirp vs anti-chirp) -/

noncomputable def nu_sym (m1 m2 : ℝ) : ℝ :=
  (m1 * m2) / (m1 + m2) ^ 2

noncomputable def compacidad (M R : ℝ) : ℝ :=
  2 * M / R

noncomputable def omega_kepler (M R : ℝ) : ℝ :=
  Real.sqrt (M / R ^ 3)

/-- 6. Cotas exactas y condición de saturación para la razón de masa simétrica `ν`. -/
theorem razon_masa_simetrica_acotada (m1 m2 : ℝ) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    0 < nu_sym m1 m2 ∧
    nu_sym m1 m2 ≤ 1 / 4 ∧
    (nu_sym m1 m2 = 1 / 4 ↔ m1 = m2) := by
  have hsum_pos : 0 < m1 + m2 := by linarith
  have hden_pos : 0 < (m1 + m2) ^ 2 := sq_pos_of_pos hsum_pos
  have hden_ne : (m1 + m2) ^ 2 ≠ 0 := ne_of_gt hden_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold nu_sym
    positivity
  · unfold nu_sym
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (m1 - m2)]
  · constructor
    · intro heq
      unfold nu_sym at heq
      have hcross : m1 * m2 * 4 = 1 * (m1 + m2) ^ 2 := by
        exact (div_eq_div_iff hden_ne (by norm_num : (4 : ℝ) ≠ 0)).mp heq
      have hdiff_sq : (m1 - m2) ^ 2 = 0 := by linarith
      have hdiff : m1 - m2 = 0 := sq_eq_zero_iff.mp hdiff_sq
      linarith
    · intro hmeq
      subst hmeq
      unfold nu_sym
      have hm1_ne : m1 ≠ 0 := ne_of_gt hm1
      field_simp [hm1_ne]
      ring

/-- 7. Relación entre compacidad orbital y velocidad kepleriana, junto con valores en
`R = 6M` (ISCO de Schwarzschild) y `R = 3M` (esfera de fotones). -/
theorem compacidad_orbital_kepler (M R v : ℝ) (hM : 0 < M) (_hR : 0 < R) (hv : v ^ 2 = M / R) :
    compacidad M R = 2 * v ^ 2 ∧
    compacidad M (6 * M) = 1 / 3 ∧
    compacidad M (3 * M) = 2 / 3 := by
  have hMne : M ≠ 0 := ne_of_gt hM
  refine ⟨?_, ?_, ?_⟩
  · unfold compacidad
    rw [hv]
    ring
  · unfold compacidad
    field_simp [hMne]
    norm_num
  · unfold compacidad
    field_simp [hMne]

/-- 8. Cota de la mediante para la compacidad al contacto `(m1 + m2, R1 + R2)` y su
consecuencia de superación de umbral por al menos un cuerpo. -/
theorem cota_compacidad_contacto (m1 m2 R1 R2 : ℝ)
    (_hm1 : 0 < m1) (_hm2 : 0 < m2) (hR1 : 0 < R1) (hR2 : 0 < R2) :
    min (compacidad m1 R1) (compacidad m2 R2) ≤ compacidad (m1 + m2) (R1 + R2) ∧
    compacidad (m1 + m2) (R1 + R2) ≤ max (compacidad m1 R1) (compacidad m2 R2) ∧
    (∀ C0 : ℝ, C0 < compacidad (m1 + m2) (R1 + R2) →
      C0 < compacidad m1 R1 ∨ C0 < compacidad m2 R2) := by
  have hsum : 0 < R1 + R2 := by linarith
  have hR1ne : R1 ≠ 0 := ne_of_gt hR1
  have hR2ne : R2 ≠ 0 := ne_of_gt hR2
  have hmin :
      min (compacidad m1 R1) (compacidad m2 R2) ≤ compacidad (m1 + m2) (R1 + R2) := by
    unfold compacidad
    rw [le_div_iff₀ hsum]
    have h1 : min (2 * m1 / R1) (2 * m2 / R2) * R1 ≤ 2 * m1 := by
      calc
        min (2 * m1 / R1) (2 * m2 / R2) * R1
            ≤ (2 * m1 / R1) * R1 := mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hR1)
        _ = 2 * m1 := div_mul_cancel₀ _ hR1ne
    have h2 : min (2 * m1 / R1) (2 * m2 / R2) * R2 ≤ 2 * m2 := by
      calc
        min (2 * m1 / R1) (2 * m2 / R2) * R2
            ≤ (2 * m2 / R2) * R2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hR2)
        _ = 2 * m2 := div_mul_cancel₀ _ hR2ne
    linarith
  have hmax :
      compacidad (m1 + m2) (R1 + R2) ≤ max (compacidad m1 R1) (compacidad m2 R2) := by
    unfold compacidad
    rw [div_le_iff₀ hsum]
    have h1 : 2 * m1 ≤ max (2 * m1 / R1) (2 * m2 / R2) * R1 := by
      calc
        2 * m1 = (2 * m1 / R1) * R1 := (div_mul_cancel₀ _ hR1ne).symm
        _ ≤ max (2 * m1 / R1) (2 * m2 / R2) * R1 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hR1)
    have h2 : 2 * m2 ≤ max (2 * m1 / R1) (2 * m2 / R2) * R2 := by
      calc
        2 * m2 = (2 * m2 / R2) * R2 := (div_mul_cancel₀ _ hR2ne).symm
        _ ≤ max (2 * m1 / R1) (2 * m2 / R2) * R2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hR2)
    linarith
  refine ⟨hmin, hmax, ?_⟩
  intro C0 hC0
  exact lt_max_iff.mp (lt_of_lt_of_le hC0 hmax)

/-- 9. Monotonía estricta decreciente de la frecuencia kepleriana respecto a la separación
orbital (chirp al acercarse `R1 → R2`, anti-chirp al alejarse). -/
theorem chirp_vs_antichirp (M R1 R2 : ℝ) (hM : 0 < M) (hR2 : 0 < R2) (hR : R2 < R1) :
    omega_kepler M R1 < omega_kepler M R2 := by
  unfold omega_kepler
  have hR1 : 0 < R1 := lt_trans hR2 hR
  have hpow : R2 ^ 3 < R1 ^ 3 := pow_lt_pow_left₀ hR (le_of_lt hR2) (by norm_num)
  have hdiv : M / R1 ^ 3 < M / R2 ^ 3 :=
    div_lt_div_of_pos_left hM (by positivity) hpow
  exact Real.sqrt_lt_sqrt (by positivity) hdiv

/-! ## Familia 3 · Duración causal, visibilidad y obstrucción de eco -/

/-- 10. Degeneración duración-compacidad: una misma escala causal `R = c * δt` admite
tanto objetos sub-horizonte (`compacidad < 1`) como super-compactos (`1 < compacidad`). -/
theorem degeneracion_duracion_compacidad (δt c : ℝ) (hδt : 0 < δt) (hc : 0 < c) :
    let R := c * δt
    ∃ M1 M2 : ℝ, (0 < M1 ∧ 0 < M2) ∧ compacidad M1 R < 1 ∧ 1 < compacidad M2 R := by
  intro R
  have hR : 0 < R := mul_pos hc hδt
  have hRne : R ≠ 0 := ne_of_gt hR
  refine ⟨R / 4, R, ⟨by linarith, hR⟩, ?_, ?_⟩
  · unfold compacidad
    have h1 : 2 * (R / 4) / R = 1 / 2 := by
      field_simp [hRne]
      norm_num
    linarith
  · unfold compacidad
    have h2 : 2 * R / R = 2 := by
      field_simp [hRne]
    linarith

def detectado (vis em : Prop) : Prop :=
  vis ∧ em

/-- 11. Obstrucción de visibilidad: la no detección no distingue ausencia de emisión de
emisión sin visibilidad. -/
theorem visibilidad_no_deteccion :
    ∃ vis1 em1 vis2 em2 : Prop,
      (¬ detectado vis1 em1 ∧ ¬ em1) ∧ (¬ detectado vis2 em2 ∧ em2 ∧ ¬ vis2) :=
  ⟨True, False, False, True, ⟨fun h => h.2, id⟩, ⟨fun h => h.1, trivial, id⟩⟩

/-- 12. Indistinguibilidad en ventana corta: dos señales idénticas antes del umbral `T_eco`
son indistinguibles para cualquier funcional restringido a `{t : ℝ // t < T_eco}`. -/
theorem ventana_corta_indistinguible (T_eco : ℝ) (s1 s2 : ℝ → ℝ)
    (h : ∀ t, t < T_eco → s1 t = s2 t)
    (F : ({t : ℝ // t < T_eco} → ℝ) → Prop) :
    F (fun x => s1 x.1) ↔ F (fun x => s2 x.1) := by
  have hfun : (fun x : {t : ℝ // t < T_eco} => s1 x.1) = (fun x => s2 x.1) := by
    funext x
    exact h x.1 x.2
  rw [hfun]

/-! ## Auditoría de axiomas de todos los teoremas -/

#print axioms area_kerr_pos
#print axioms area_kerr_le_schwarzschild
#print axioms criterio_area_suficiente
#print axioms criterio_spin_critico
#print axioms techo_eficiencia_hawking
#print axioms asimetria_temporal_area
#print axioms razon_masa_simetrica_acotada
#print axioms compacidad_orbital_kepler
#print axioms cota_compacidad_contacto
#print axioms chirp_vs_antichirp
#print axioms degeneracion_duracion_compacidad
#print axioms visibilidad_no_deteccion
#print axioms ventana_corta_indistinguible
