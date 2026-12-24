import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Verificación formal — Emisor y Propagación (`EmisorPropagacion.lean`)

Formalización en Lean 4.37.0-rc1 + Mathlib de las cuatro familias de proposiciones
descritas en `material/ESPECIFICACION.md`:
1. Curvatura de alta latitud (HLE) y degeneración escala–velocidad.
2. Corrimiento espectral en carta retardada saliente y degeneración Doppler.
3. Identidad de Misner–Sharp / Hayward y signos de expansiones nulas.
4. Partición del plano `(β, α)` y límite de inferencia observable.
-/

noncomputable section

/-! ## Familia 1 · Curvatura de alta latitud (HLE) y degeneración escala–velocidad -/

def dt_curv (R c cosθ : ℝ) : ℝ := (R / c) * (1 - cosθ)

def t_c (R c β : ℝ) : ℝ := ((1 - β) * R) / (β * c)

def doppler_ratio (β cosθ : ℝ) : ℝ := (1 - β * cosθ) / (1 - β)

def pendiente_eff (βs dt tc : ℝ) : ℝ := (2 + βs) * (dt / (dt + tc))

/-- Teorema 1: Identidad entre razón Doppler y cociente de escala temporal HLE. -/
theorem hle_doppler_eq (R c β cosθ : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hβ0 : 0 < β) (hβ1 : β < 1) :
    doppler_ratio β cosθ = 1 + dt_curv R c cosθ / t_c R c β := by
  unfold doppler_ratio dt_curv t_c
  have h1β : 1 - β ≠ 0 := by linarith
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hβ0' : β ≠ 0 := ne_of_gt hβ0
  field_simp [h1β, hR0, hc0, hβ0']
  ring

/-- Teorema 2: Acotación y monotonicidad estricta de la pendiente efectiva `pendiente_eff`. -/
theorem pendiente_eff_acotada (βs dt tc : ℝ)
    (htc : 0 < tc) (hdt : 0 < dt) (hβs : 0 < 2 + βs) :
    (0 < pendiente_eff βs dt tc ∧ pendiente_eff βs dt tc < 2 + βs) ∧
      (∀ dt₁ dt₂ : ℝ, 0 < dt₁ → dt₁ < dt₂ →
        pendiente_eff βs dt₁ tc < pendiente_eff βs dt₂ tc) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold pendiente_eff
    have hden : 0 < dt + tc := by linarith
    positivity
  · unfold pendiente_eff
    have hden : 0 < dt + tc := by linarith
    have hfrac : dt / (dt + tc) < 1 := (div_lt_one hden).mpr (by linarith)
    nlinarith
  · intro dt₁ dt₂ hdt₁ hlt
    unfold pendiente_eff
    have hd1 : 0 < dt₁ + tc := by linarith
    have hd2 : 0 < dt₂ + tc := by linarith
    have hd1ne : dt₁ + tc ≠ 0 := ne_of_gt hd1
    have hd2ne : dt₂ + tc ≠ 0 := ne_of_gt hd2
    have hdiff : dt₂ / (dt₂ + tc) - dt₁ / (dt₁ + tc) =
        (dt₂ - dt₁) * tc / ((dt₂ + tc) * (dt₁ + tc)) := by
      field_simp [hd1ne, hd2ne]
      ring
    have hsub : 0 < dt₂ - dt₁ := by linarith
    have hdiff_pos : 0 < dt₂ / (dt₂ + tc) - dt₁ / (dt₁ + tc) := by
      rw [hdiff]
      positivity
    nlinarith

/-- Teorema 3: Degeneración radio–velocidad en la escala temporal `t_c`. -/
theorem degeneracion_radio_velocidad :
    ∃ R₁ R₂ β₁ β₂ : ℝ,
      0 < R₁ ∧ 0 < R₂ ∧ 0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧
      R₁ ≠ R₂ ∧ β₁ ≠ β₂ ∧
      ∀ c : ℝ, 0 < c → t_c R₁ c β₁ = t_c R₂ c β₂ := by
  refine ⟨1, 1 / 2, 1 / 2, 1 / 3,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro c hc
  unfold t_c
  have hc0 : c ≠ 0 := ne_of_gt hc
  field_simp [hc0]
  ring

/-! ## Familia 2 · Corrimiento espectral en carta retardada saliente y degeneración Doppler -/

/-- Teorema 4: Identidad de energía radial al cuadrado en carta retardada saliente. -/
theorem energia_radial_sq (r m udot rdot E : ℝ)
    (hr : 0 < r)
    (h_norm : (1 - 2 * m / r) * udot ^ 2 + 2 * udot * rdot = 1)
    (hudot : 0 < udot)
    (hE : E = (1 - 2 * m / r) * udot + rdot) :
    rdot ^ 2 = E ^ 2 - (1 - 2 * m / r) := by
  have _ := hr
  have _ := hudot
  calc
    rdot ^ 2 = ((1 - 2 * m / r) * udot + rdot) ^ 2
        - (1 - 2 * m / r) * ((1 - 2 * m / r) * udot ^ 2 + 2 * udot * rdot) := by ring
    _ = E ^ 2 - (1 - 2 * m / r) := by rw [← hE, h_norm]; ring

/-- Teorema 5: Corrimiento espectral finito y estrictamente positivo en carta retardada saliente. -/
theorem corrimiento_finito_en_horizonte_e_interior (r m udot rdot E : ℝ)
    (hr : 0 < r)
    (h_norm : (1 - 2 * m / r) * udot ^ 2 + 2 * udot * rdot = 1)
    (hudot : 0 < udot)
    (hE : E = (1 - 2 * m / r) * udot + rdot) :
    (rdot + E) * udot = 1 ∧ 1 / udot = rdot + E ∧ 0 < rdot + E ∧ 0 < 1 / udot := by
  have _ := hr
  have hprod : (rdot + E) * udot = 1 := by
    rw [hE]
    calc
      (rdot + ((1 - 2 * m / r) * udot + rdot)) * udot
          = (1 - 2 * m / r) * udot ^ 2 + 2 * udot * rdot := by ring
      _ = 1 := h_norm
  have hudot0 : udot ≠ 0 := ne_of_gt hudot
  have hinv : 1 / udot = rdot + E := by
    field_simp [hudot0]
    rw [mul_comm]
    exact hprod.symm
  have hpos_inv : 0 < 1 / udot := by positivity
  have hpos_sum : 0 < rdot + E := by linarith
  exact ⟨hprod, hinv, hpos_sum, hpos_inv⟩

/-- Testigo explícito 5a (horizonte `r = 2 * m`, `m > 0`). -/
theorem testigo_horizonte (m : ℝ) (hm : 0 < m) :
    ∃ udot rdot E : ℝ,
      0 < 2 * m ∧
      (1 - 2 * m / (2 * m)) * udot ^ 2 + 2 * udot * rdot = 1 ∧
      E = (1 - 2 * m / (2 * m)) * udot + rdot ∧
      0 < udot ∧
      0 < 1 / udot ∧
      1 / udot = rdot + E := by
  refine ⟨1 / 2, 1, 1, by linarith, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · have hm0 : m ≠ 0 := ne_of_gt hm
    field_simp [hm0]
    ring
  · have hm0 : m ≠ 0 := ne_of_gt hm
    field_simp [hm0]
    ring

/-- Testigo explícito 5b (interior `r = m`, `m > 0`). -/
theorem testigo_interior (m : ℝ) (hm : 0 < m) :
    ∃ udot rdot E : ℝ,
      0 < m ∧
      (1 - 2 * m / m) * udot ^ 2 + 2 * udot * rdot = 1 ∧
      E = (1 - 2 * m / m) * udot + rdot ∧
      0 < udot ∧
      0 < 1 / udot ∧
      1 / udot = rdot + E := by
  refine ⟨1 / 3, 5 / 3, 4 / 3, hm, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · have hm0 : m ≠ 0 := ne_of_gt hm
    field_simp [hm0]
    ring
  · have hm0 : m ≠ 0 := ne_of_gt hm
    field_simp [hm0]
    ring

/-- Teorema 6: Ablandamiento espectral monótono al crecer el radio `r₁ < r₂`. -/
theorem ablandamiento_monotono_salida (m r₁ r₂ E : ℝ)
    (hm : 0 < m) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hdom : 0 ≤ E ^ 2 - 1 + 2 * m / r₂) :
    E + Real.sqrt (E ^ 2 - 1 + 2 * m / r₂) < E + Real.sqrt (E ^ 2 - 1 + 2 * m / r₁) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hr₁0 : r₁ ≠ 0 := ne_of_gt hr₁
  have hr₂0 : r₂ ≠ 0 := ne_of_gt hr₂
  have hdiff : 2 * m / r₁ - 2 * m / r₂ = 2 * m * (r₂ - r₁) / (r₁ * r₂) := by
    field_simp [hr₁0, hr₂0]
  have hsub : 0 < r₂ - r₁ := by linarith
  have hdiff_pos : 0 < 2 * m / r₁ - 2 * m / r₂ := by
    rw [hdiff]
    positivity
  have hlt : E ^ 2 - 1 + 2 * m / r₂ < E ^ 2 - 1 + 2 * m / r₁ := by linarith
  have hsqrt : Real.sqrt (E ^ 2 - 1 + 2 * m / r₂) < Real.sqrt (E ^ 2 - 1 + 2 * m / r₁) :=
    Real.sqrt_lt_sqrt hdom hlt
  linarith

/-- Teorema 7: Indistinguibilidad respecto a un corrimiento Doppler relativista en espacio plano. -/
theorem indistinguibilidad_doppler_plano (g : ℝ) (hg : 0 < g) :
    ∃ v : ℝ, (-1 < v ∧ v < 1) ∧ Real.sqrt ((1 + v) / (1 - v)) = g := by
  have hden : 0 < g ^ 2 + 1 := by positivity
  have hden0 : g ^ 2 + 1 ≠ 0 := ne_of_gt hden
  refine ⟨(g ^ 2 - 1) / (g ^ 2 + 1), ⟨?_, ?_⟩, ?_⟩
  · have hdiff : (g ^ 2 - 1) / (g ^ 2 + 1) - (-1) = 2 * g ^ 2 / (g ^ 2 + 1) := by
      field_simp [hden0]
      ring
    have hpos : 0 < 2 * g ^ 2 / (g ^ 2 + 1) := by positivity
    linarith
  · have hdiff : 1 - (g ^ 2 - 1) / (g ^ 2 + 1) = 2 / (g ^ 2 + 1) := by
      field_simp [hden0]
      ring
    have hpos : 0 < 2 / (g ^ 2 + 1) := by positivity
    linarith
  · have h1pv : 1 + (g ^ 2 - 1) / (g ^ 2 + 1) = 2 * g ^ 2 / (g ^ 2 + 1) := by
      field_simp [hden0]
      ring
    have h1mv : 1 - (g ^ 2 - 1) / (g ^ 2 + 1) = 2 / (g ^ 2 + 1) := by
      field_simp [hden0]
      ring
    rw [h1pv, h1mv]
    have hratio : (2 * g ^ 2 / (g ^ 2 + 1)) / (2 / (g ^ 2 + 1)) = g ^ 2 := by
      field_simp [hden0]
    rw [hratio]
    exact Real.sqrt_sq (le_of_lt hg)

/-! ## Familia 3 · Identidad de Misner–Sharp / Hayward y signos de expansiones nulas -/

def compacidad (M R : ℝ) : ℝ := 2 * M / R

def theta_p (R U S : ℝ) : ℝ := (2 / R) * (U + S)

def theta_m (R U S : ℝ) : ℝ := (2 / R) * (U - S)

/-- Teorema 8: Identidad de Misner–Sharp / Hayward para el producto de expansiones nulas. -/
theorem identidad_misner_sharp (R C U S : ℝ)
    (hR : 0 < R) (hUS : U ^ 2 - S ^ 2 = C - 1) :
    theta_p R U S * theta_m R U S = (4 / R ^ 2) * (C - 1) := by
  unfold theta_p theta_m
  have hR0 : R ≠ 0 := ne_of_gt hR
  calc
    (2 / R) * (U + S) * ((2 / R) * (U - S))
        = (4 / R ^ 2) * (U ^ 2 - S ^ 2) := by field_simp [hR0]; ring
    _ = (4 / R ^ 2) * (C - 1) := by rw [hUS]

/-- Corolario 8b: Especialización de la identidad de Misner–Sharp con `C = 2 * M / R`. -/
theorem identidad_misner_sharp_masa (R M U S : ℝ)
    (hR : 0 < R) (hUS : U ^ 2 - S ^ 2 = compacidad M R - 1) :
    theta_p R U S * theta_m R U S = (4 / R ^ 2) * (compacidad M R - 1) :=
  identidad_misner_sharp R (compacidad M R) U S hR hUS

/-- Teorema 9: Caracterización de región antiatrapada en términos de compacidad y `U > 0`. -/
theorem antiatrapada_iff_compacidad (R C U S : ℝ)
    (hR : 0 < R) (hUS : U ^ 2 - S ^ 2 = C - 1) :
    (0 < theta_p R U S ∧ 0 < theta_m R U S) ↔ (1 < C ∧ 0 < U) := by
  unfold theta_p theta_m
  have h2R : 0 < 2 / R := by positivity
  constructor
  · rintro ⟨hp, hm⟩
    have h1 : 0 < U + S := by nlinarith
    have h2 : 0 < U - S := by nlinarith
    constructor
    · nlinarith
    · linarith
  · rintro ⟨hC, hU⟩
    have hprod : 0 < (U + S) * (U - S) := by nlinarith
    have h1 : 0 < U + S := by
      rcases lt_or_ge 0 (U + S) with h | h
      · exact h
      · have h2 : 0 < U - S := by linarith
        nlinarith
    have h2 : 0 < U - S := by
      rcases lt_or_ge 0 (U - S) with h | h
      · exact h
      · have h1' : 0 < U + S := by linarith
        nlinarith
    exact ⟨mul_pos h2R h1, mul_pos h2R h2⟩

/-- Teorema 10: Caracterización de región atrapada en términos de compacidad y `U < 0`. -/
theorem atrapada_iff_compacidad (R C U S : ℝ)
    (hR : 0 < R) (hUS : U ^ 2 - S ^ 2 = C - 1) :
    (theta_p R U S < 0 ∧ theta_m R U S < 0) ↔ (1 < C ∧ U < 0) := by
  unfold theta_p theta_m
  have h2R : 0 < 2 / R := by positivity
  constructor
  · rintro ⟨hp, hm⟩
    have h1 : U + S < 0 := by nlinarith
    have h2 : U - S < 0 := by nlinarith
    constructor
    · nlinarith
    · linarith
  · rintro ⟨hC, hU⟩
    have hprod : 0 < (U + S) * (U - S) := by nlinarith
    have h1 : U + S < 0 := by
      rcases lt_or_ge (U + S) 0 with h | h
      · exact h
      · have h2 : U - S < 0 := by linarith
        nlinarith
    have h2 : U - S < 0 := by
      rcases lt_or_ge (U - S) 0 with h | h
      · exact h
      · have h1' : U + S < 0 := by linarith
        nlinarith
    exact ⟨mul_neg_of_pos_of_neg h2R h1, mul_neg_of_pos_of_neg h2R h2⟩

/-- Teorema 11: En región ordinaria (`C < 1`) las expansiones nulas tienen signos opuestos. -/
theorem ordinaria_signos_opuestos (R C U S : ℝ)
    (hR : 0 < R) (hUS : U ^ 2 - S ^ 2 = C - 1) (hC : C < 1) :
    theta_p R U S * theta_m R U S < 0 ∧ ¬ (0 < theta_p R U S ∧ 0 < theta_m R U S) := by
  have hid := identidad_misner_sharp R C U S hR hUS
  have hcoeff : 0 < 4 / R ^ 2 := by positivity
  have hneg : theta_p R U S * theta_m R U S < 0 := by
    rw [hid]
    nlinarith
  refine ⟨hneg, ?_⟩
  rintro ⟨hp, hm⟩
  have hpos : 0 < theta_p R U S * theta_m R U S := mul_pos hp hm
  linarith

/-! ## Familia 4 · Partición del plano `(β, α)` y límite de inferencia -/

def alpha_cool (β : ℝ) : ℝ := (3 * β - 1) / 2

def alpha_ism (β : ℝ) : ℝ := (3 * β) / 2

def alpha_wind (β : ℝ) : ℝ := (3 * β + 1) / 2

def alpha_jb1 (β : ℝ) : ℝ := 2 * β

def alpha_jb2 (β : ℝ) : ℝ := 2 * β + 1

def alpha_hle (β : ℝ) : ℝ := 2 + β

/-- Teorema 12: Cadena estricta de relaciones de cierre frente a la recta HLE bajo `β < 3`. -/
theorem cadena_cierre_vs_hle (β : ℝ) (hβ : β < 3) :
    alpha_cool β < alpha_ism β ∧
      alpha_ism β < alpha_wind β ∧
      alpha_wind β < alpha_hle β := by
  unfold alpha_cool alpha_ism alpha_wind alpha_hle
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Teorema 13: Regiones de cruce entre jet break y la recta HLE. -/
theorem jetbreak_vs_hle (β : ℝ) :
    (alpha_jb1 β < alpha_hle β ↔ β < 2) ∧
      (alpha_jb2 β < alpha_hle β ↔ β < 1) := by
  unfold alpha_jb1 alpha_jb2 alpha_hle
  constructor <;> constructor <;> intro h <;> linarith

/-- Teorema 14: Imposibilidad de regla observable exacta ante estados indistinguibles. -/
theorem limite_inferencia_observable {Estado Observable : Type*}
    (obs : Estado → Observable) (P : Estado → Prop)
    (h : ∃ a b : Estado, obs a = obs b ∧ P a ∧ ¬ P b) :
    ¬ ∃ regla : Observable → Prop, ∀ x : Estado, regla (obs x) ↔ P x := by
  rintro ⟨regla, hregla⟩
  rcases h with ⟨a, b, hab, hPa, hnPb⟩
  have hra : regla (obs a) := (hregla a).mpr hPa
  rw [hab] at hra
  exact hnPb ((hregla b).mp hra)

end

/-! ## Auditoría completa de axiomas (`#print axioms`) -/

#print axioms hle_doppler_eq
#print axioms pendiente_eff_acotada
#print axioms degeneracion_radio_velocidad
#print axioms energia_radial_sq
#print axioms corrimiento_finito_en_horizonte_e_interior
#print axioms testigo_horizonte
#print axioms testigo_interior
#print axioms ablandamiento_monotono_salida
#print axioms indistinguibilidad_doppler_plano
#print axioms identidad_misner_sharp
#print axioms identidad_misner_sharp_masa
#print axioms antiatrapada_iff_compacidad
#print axioms atrapada_iff_compacidad
#print axioms ordinaria_signos_opuestos
#print axioms cadena_cierre_vs_hle
#print axioms jetbreak_vs_hle
#print axioms limite_inferencia_observable
