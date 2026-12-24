import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Formalización de *stacking* y decoherencia de ecos (`StackingEcos.lean`)

Contiene exactamente los 7 teoremas especificados en `material/especificacion_lean.md`,
verificados en Lean `v4.37.0-rc1` con Mathlib.
-/

/--
1. Para `N > 0` y `μ > 0`, la razón señal-a-ruido del *stacking* de `N` eventos
independientes con exceso medio `μ` y desviación `√N` satisface
`(N * μ) / √N = √N * μ`, y es estrictamente creciente en `N` para `0 < N₁ < N₂`.
-/
theorem ganancia_snr_stacking_cuadratico
    (N N₁ N₂ : ℕ) (μ : ℝ)
    (hN : 0 < N) (hμ : 0 < μ) (hN₁ : 0 < N₁) (hN₁₂ : N₁ < N₂) :
    ((N : ℝ) * μ) / Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) * μ ∧
    Real.sqrt (N₁ : ℝ) * μ < Real.sqrt (N₂ : ℝ) * μ := by
  constructor
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    rw [div_eq_iff hsqrt_pos.ne']
    calc
      (N : ℝ) * μ = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * μ := by
        rw [Real.mul_self_sqrt hNpos.le]
      _ = Real.sqrt (N : ℝ) * μ * Real.sqrt (N : ℝ) := by ring
  · have hN₁_nonneg : (0 : ℝ) ≤ (N₁ : ℝ) := (Nat.cast_pos.mpr hN₁).le
    have hlt_real : (N₁ : ℝ) < (N₂ : ℝ) := Nat.cast_lt.mpr hN₁₂
    have hsqrt_lt : Real.sqrt (N₁ : ℝ) < Real.sqrt (N₂ : ℝ) :=
      Real.sqrt_lt_sqrt hN₁_nonneg hlt_real
    exact mul_lt_mul_of_pos_right hsqrt_lt hμ

/--
2. Si cada evento aporta una potencia estrictamente positiva (`0 < s i`),
la suma acumulada de *stacking* crece estrictamente al añadir un evento más.
-/
theorem monotonia_potencia_stacking_por_eventos
    (s : ℕ → ℝ) (hs : ∀ i : ℕ, 0 < s i) (N : ℕ) :
    ∑ i ∈ Finset.range N, s i < ∑ i ∈ Finset.range (N + 1), s i := by
  rw [Finset.sum_range_succ]
  linarith [hs N]

/--
3. Para cualquier desfase `δ` con `cos δ < 1`, la amplitud coherente apilada
de dos eventos `1 + cos δ` es estrictamente menor que `2` (el óptimo en fase
`δ = 0`); y en `δ = π` se cancela exactamente (`1 + cos π = 0`).
-/
theorem decoherencia_por_desfase_en_stacking
    (δ : ℝ) (hδ : Real.cos δ < 1) :
    1 + Real.cos δ < 2 ∧ 1 + Real.cos Real.pi = 0 := by
  refine ⟨by linarith, ?_⟩
  rw [Real.cos_pi]
  norm_num

/--
4. Si `0 < T₁ < dt_eco ≤ T₂` y una señal causal de eco `s_eco` se anula antes de
`dt_eco` pero es no nula en `dt_eco`, entonces queda censurada en `(-∞, T₁]` y es
estrictamente observable dentro de `(-∞, T₂]`.
-/
theorem expansion_ventana_desbloquea_ecos_tardios
    (T₁ T₂ dt_eco : ℝ) (s_eco : ℝ → ℝ)
    (hT₁ : 0 < T₁) (hT₁_lt : T₁ < dt_eco) (hdt_le : dt_eco ≤ T₂)
    (h_causal : ∀ t : ℝ, t < dt_eco → s_eco t = 0)
    (h_eco : s_eco dt_eco ≠ 0) :
    (∀ t : ℝ, t ≤ T₁ → s_eco t = 0) ∧ (∃ t : ℝ, t ≤ T₂ ∧ s_eco t ≠ 0) := by
  have _ : 0 < T₁ := hT₁
  refine ⟨?_, ⟨dt_eco, hdt_le, h_eco⟩⟩
  intro t ht
  exact h_causal t (lt_of_le_of_lt ht hT₁_lt)

/--
5. Para todo umbral finito positivo `τ > 0` y potencia positiva `c > 0`,
existe una reflectividad estrictamente positiva `γ > 0` tal que `c * γ^2 < τ`.
-/
theorem cota_inferior_reflectividad_no_excluida
    (τ c : ℝ) (hτ : 0 < τ) (hc : 0 < c) :
    ∃ γ : ℝ, 0 < γ ∧ c * γ ^ 2 < τ := by
  have h2c : 0 < 2 * c := by linarith
  have hfrac : 0 < τ / (2 * c) := div_pos hτ h2c
  refine ⟨Real.sqrt (τ / (2 * c)), Real.sqrt_pos.mpr hfrac, ?_⟩
  rw [Real.sq_sqrt hfrac.le]
  have hc_ne : c ≠ 0 := hc.ne'
  have hval : c * (τ / (2 * c)) = τ / 2 := by
    field_simp [hc_ne]
  rw [hval]
  linarith

/--
6. La suma de cuadrados de una lista real es invariante bajo permutaciones,
por lo que el estadístico de *stacking* no depende del orden de los eventos.
-/
theorem invarianza_permutacion_estadistico_stack
    (xs ys : List ℝ) (h : xs.Perm ys) :
    (xs.map (fun x => x ^ 2)).sum = (ys.map (fun x => x ^ 2)).sum :=
  (h.map (fun x => x ^ 2)).sum_eq

/--
7. Imposibilidad lógica constructiva: si dos teorías `t₁` y `t₂` producen el
mismo observable de pila finita (`obs t₁ = obs t₂`) pero difieren en una
propiedad universal `P`, ningún clasificador booleano que solo vea `obs` puede
decidir `P`.
-/
theorem no_identificabilidad_global_por_pila_nula
    {α β : Type*} (t₁ t₂ : α) (obs : α → β) (P : α → Prop)
    (hobs : obs t₁ = obs t₂) (hP₁ : P t₁) (hP₂ : ¬ P t₂) :
    ¬ ∃ dec : β → Bool, ∀ t : α, dec (obs t) = true ↔ P t := by
  intro ⟨dec, hdec⟩
  have h1 : dec (obs t₁) = true := (hdec t₁).mpr hP₁
  have h2 : dec (obs t₂) = true := hobs ▸ h1
  exact hP₂ ((hdec t₂).mp h2)

#print axioms ganancia_snr_stacking_cuadratico
#print axioms monotonia_potencia_stacking_por_eventos
#print axioms decoherencia_por_desfase_en_stacking
#print axioms expansion_ventana_desbloquea_ecos_tardios
#print axioms cota_inferior_reflectividad_no_excluida
#print axioms invarianza_permutacion_estadistico_stack
#print axioms no_identificabilidad_global_por_pila_nula
