import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Formalización en Lean 4 de ecos post-horizonte (`caja-L5B`)

Contiene los 7 teoremas solicitados en `material/especificacion_lean.md`,
más un lema explícito de frontera/contraejemplo para el caso `γ = 0, K ≥ 1`
en el teorema 3 (donde la desigualdad estricta `< 1 / (1 - γ ^ 2)` se
convierte en igualdad `1 = 1`).
-/

/-- Perfil ideal de amplitud del eco `k`-ésimo con factor de reflectividad `γ`. -/
def perfilEco (γ : ℝ) (k : ℕ) : ℝ := (-1 : ℝ) ^ (k + 1) * γ ^ k

/-- Observable ideal del tren de ecos: sucesión de amplitudes y retardo de cavidad. -/
def trenEcosIdeal {α : Type*} (gamma : α → ℝ) (dtEco : α → ℝ) (M : α) :
    (ℕ → ℝ) × ℝ :=
  (perfilEco (gamma M), dtEco M)

/-- 1. El retardo de cavidad `2 * t_M * (-Real.log ε)` es estrictamente positivo
    para `0 < t_M` y `0 < ε < 1` (en particular para `0 < ε < 1/2`). -/
theorem retardo_eco_positivo_por_cavidad
    (t_M ε : ℝ) (ht : 0 < t_M) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < 2 * t_M * (-Real.log ε) := by
  have hlog : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hneg : 0 < -Real.log ε := neg_pos.mpr hlog
  have h2t : 0 < 2 * t_M := mul_pos (by norm_num) ht
  exact mul_pos h2t hneg

/-- 2. Acercar la barrera reflectante al horizonte (`0 < ε₁ < ε₂ < 1`) aumenta
    estrictamente el retardo de eco. -/
theorem retardo_eco_crece_al_acercar_barrera
    (t_M ε₁ ε₂ : ℝ) (ht : 0 < t_M) (hε₁ : 0 < ε₁) (h12 : ε₁ < ε₂) (hε₂ : ε₂ < 1) :
    2 * t_M * (-Real.log ε₂) < 2 * t_M * (-Real.log ε₁) := by
  let _ := hε₂
  have hlog : Real.log ε₁ < Real.log ε₂ := Real.log_lt_log hε₁ h12
  have hneg : -Real.log ε₂ < -Real.log ε₁ := neg_lt_neg hlog
  have h2t : 0 < 2 * t_M := mul_pos (by norm_num) ht
  exact mul_lt_mul_of_pos_left hneg h2t

/-- 3. Identidad geométrica exacta y cota de energía acumulada normalizada.
    Nota de rigor: para `0 ≤ γ < 1` se cumple siempre la identidad y la cota `≤`;
    la desigualdad estricta `< 1 / (1 - γ ^ 2)` equivale exactamente a `0 < γ ∨ K = 0`
    (falla únicamente en la frontera `γ = 0, K ≥ 1`, donde ambos lados valen `1`). -/
theorem energia_tren_ecos_amortiguados
    (K : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (1 - γ ^ 2) * (∑ k ∈ Finset.range K, (γ ^ 2) ^ k) = 1 - (γ ^ 2) ^ K ∧
    ∑ k ∈ Finset.range K, (γ ^ 2) ^ k ≤ 1 / (1 - γ ^ 2) ∧
    (∑ k ∈ Finset.range K, (γ ^ 2) ^ k < 1 / (1 - γ ^ 2) ↔ (0 < γ ∨ K = 0)) := by
  have hident : (1 - γ ^ 2) * (∑ k ∈ Finset.range K, (γ ^ 2) ^ k) = 1 - (γ ^ 2) ^ K := by
    induction K with
    | zero =>
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hγ2_lt : γ ^ 2 < 1 := by nlinarith
  have hden_pos : 0 < 1 - γ ^ 2 := by linarith
  have hγ2_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hpow_nn : 0 ≤ (γ ^ 2) ^ K := pow_nonneg hγ2_nn K
  have hle : ∑ k ∈ Finset.range K, (γ ^ 2) ^ k ≤ 1 / (1 - γ ^ 2) := by
    rw [le_div_iff₀' hden_pos, hident]
    linarith
  have hiff : ∑ k ∈ Finset.range K, (γ ^ 2) ^ k < 1 / (1 - γ ^ 2) ↔ (0 < γ ∨ K = 0) := by
    rw [lt_div_iff₀' hden_pos, hident]
    constructor
    · intro hlt
      have hpow_pos : 0 < (γ ^ 2) ^ K := by linarith
      cases K with
      | zero => exact Or.inr rfl
      | succ n =>
        left
        by_contra hnot
        have hzero : γ = 0 := le_antisymm (le_of_not_gt hnot) hγ0
        rw [hzero] at hpow_pos
        simp at hpow_pos
    · intro h
      have hpow_pos : 0 < (γ ^ 2) ^ K := by
        cases h with
        | inl hγpos => exact pow_pos (pow_pos hγpos 2) K
        | inr hK0 => rw [hK0]; norm_num
      linarith
  exact ⟨hident, hle, hiff⟩

/-- Contraejemplo formal al enunciado literal estricto del teorema 3 cuando `γ = 0` y `K ≥ 1`. -/
theorem contraejemplo_energia_estricta_gamma_cero (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, ((0 : ℝ) ^ 2) ^ k = 1 / (1 - (0 : ℝ) ^ 2) ∧
    ¬ (∑ k ∈ Finset.range K, ((0 : ℝ) ^ 2) ^ k < 1 / (1 - (0 : ℝ) ^ 2)) := by
  have h3 := energia_tren_ecos_amortiguados K 0 (le_refl 0) (by norm_num)
  have hnot_strict : ¬ (∑ k ∈ Finset.range K, ((0 : ℝ) ^ 2) ^ k < 1 / (1 - (0 : ℝ) ^ 2)) := by
    intro hlt
    have hcond := h3.2.2.mp hlt
    cases hcond with
    | inl hpos => linarith
    | inr hK0 => omega
  have heq : ∑ k ∈ Finset.range K, ((0 : ℝ) ^ 2) ^ k = 1 / (1 - (0 : ℝ) ^ 2) :=
    le_antisymm h3.2.1 (le_of_not_gt hnot_strict)
  exact ⟨heq, hnot_strict⟩

/-- 4. Absorción pura clásica (`γ = 0`): todo término `k ≥ 1` se anula y la energía
    total de `K + 1` términos (incluido `k = 0`) es exactamente `1`. -/
theorem absorcion_pura_sin_ecos (K : ℕ) (γ : ℝ) (hγ : γ = 0) :
    (∀ k : ℕ, 1 ≤ k → γ ^ k = 0) ∧
    ∑ k ∈ Finset.range (K + 1), (γ ^ 2) ^ k = 1 := by
  subst hγ
  constructor
  · intro k hk
    exact zero_pow (by omega)
  · induction K with
    | zero =>
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp

/-- 5. Censura por ventana temporal finita (`0 < T_obs < dt_eco`): existen dos señales
    que coinciden puntualmente en todo `t ≤ T_obs` y difieren en `t = dt_eco`. -/
theorem censura_eco_por_ventana_finita
    (dt_eco T_obs : ℝ) (hT_pos : 0 < T_obs) (hT_lt : T_obs < dt_eco) :
    ∃ s_gr s_eco : ℝ → ℝ,
      (∀ t, s_gr t = 0) ∧
      (∀ t, t < dt_eco → s_eco t = 0) ∧
      s_eco dt_eco = 1 ∧
      (∀ t, t ≤ T_obs → s_gr t = s_eco t) ∧
      s_gr dt_eco ≠ s_eco dt_eco := by
  classical
  let _ := hT_pos
  refine ⟨fun _ => 0, fun t => if t = dt_eco then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; rfl
  · intro t ht
    simp [ne_of_lt ht]
  · simp
  · intro t ht
    have hlt : t < dt_eco := lt_of_le_of_lt ht hT_lt
    simp [ne_of_lt hlt]
  · simp

/-- 6. Degeneración entre modelos compactos distintos que comparten `(γ, dt_eco)`:
    el perfil ideal de ecos y su retardo son idénticos en ambos. -/
theorem degeneracion_eco_entre_modelos_compactos
    {α : Type*} (gamma : α → ℝ) (dtEco : α → ℝ) (M₁ M₂ : α)
    (h_distintos : M₁ ≠ M₂)
    (h_par : (gamma M₁, dtEco M₁) = (gamma M₂, dtEco M₂)) :
    M₁ ≠ M₂ ∧
    (∀ k : ℕ, perfilEco (gamma M₁) k = perfilEco (gamma M₂) k) ∧
    dtEco M₁ = dtEco M₂ ∧
    trenEcosIdeal gamma dtEco M₁ = trenEcosIdeal gamma dtEco M₂ := by
  have hγ : gamma M₁ = gamma M₂ := congrArg Prod.fst h_par
  have hdt : dtEco M₁ = dtEco M₂ := congrArg Prod.snd h_par
  refine ⟨h_distintos, ?_, hdt, ?_⟩
  · intro k
    exact congrArg (fun g => perfilEco g k) hγ
  · exact Prod.ext (congrArg perfilEco hγ) hdt

/-- 7. Imposibilidad lógica constructiva (0 axiomas): ningún clasificador sobre el
    observable puede separar perfectamente dos historias indistinguibles con distinto
    valor de verdad para `P`. -/
theorem sin_clasificador_perfecto_en_ventana_censurada
    {α β : Type*} (h1 h2 : α) (obs : α → β) (P : α → Prop)
    (hobs : obs h1 = obs h2) (hP1 : P h1) (hP2 : ¬ P h2) :
    ¬ ∃ clf : β → Bool, ∀ x, clf (obs x) = true ↔ P x := by
  intro ⟨clf, hclf⟩
  have h1t : clf (obs h1) = true := (hclf h1).mpr hP1
  have h2t : clf (obs h2) = true := hobs ▸ h1t
  exact hP2 ((hclf h2).mp h2t)

#print axioms retardo_eco_positivo_por_cavidad
#print axioms retardo_eco_crece_al_acercar_barrera
#print axioms energia_tren_ecos_amortiguados
#print axioms contraejemplo_energia_estricta_gamma_cero
#print axioms absorcion_pura_sin_ecos
#print axioms censura_eco_por_ventana_finita
#print axioms degeneracion_eco_entre_modelos_compactos
#print axioms sin_clasificador_perfecto_en_ventana_censurada
