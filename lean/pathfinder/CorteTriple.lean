import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verificación formal — Corte triple y límites de inferencia (`CorteTriple.lean`)

Módulo autocontenido en Lean 4.37.0-rc1 + Mathlib con exactamente 11 teoremas
dentro de `namespace CorteTriple`:
1. `cancela_emision_triple`: cancelación de `e` e identidad de cierre en tres estaciones.
2. `cota_prediccion_tercera`: cotas deterministas de predicción simple y ponderada para `C`.
3. `triple_intervalo_iff`: caracterización minimax de intersección común de tres intervalos.
4. `disjuntos_niegan_triple`: obstrucción por par disjunto.
5. `corte_simultaneo_con_fotones_en_vuelo`: cese en la fuente vs llegada de fotones en vuelo.
6. `primer_foton_no_identifica_cese_instantaneo`: indistinguibilidad de dos historias (0 axiomas).
7. `retorno_causal_bloquea_respuesta_instantanea`: cota de viaje redondo en Schwarzschild exterior.
8. `ocultacion_no_implica_apagado`: no detección por ocultación con emisión activa.
9. `ablandamiento_no_implica_cese_bolometrico`: caída brusca en banda dura a flujo total constante.
10. `corte_exterior_no_determina_antiatrapada`: indistinguibilidad exterior entre `C > 1` y `C < 1`.
11. `antiatrapada_equiv_compacidad_positiva`: equivalencia `(θ₊ > 0 ∧ θ₋ > 0) ↔ (C > 1 ∧ U > 0)`.

Todos los resultados son teoremas condicionales bajo sus premisas matemáticas explícitas;
no constituyen una verificación empírica ni identifican la naturaleza física de una fuente real.
-/

noncomputable section

namespace CorteTriple

/-! ## Bloque 1 · Tiempos de llegada, predicción triple e intersección de intervalos -/

/-- Tiempo de llegada en una estación con proyección geométrica `b` y error `η`. -/
def llegada (e b η : ℝ) : ℝ := e - b + η

/-- 1. En tres estaciones `A, B, C`, las tres diferencias por pares cancelan el tiempo
de emisión `e` y satisfacen la identidad de cierre `(A - B) + (B - C) = A - C`. -/
theorem cancela_emision_triple (e bA bB bC ηA ηB ηC : ℝ) :
    (llegada e bA ηA - llegada e bB ηB = (bB - bA) + (ηA - ηB)) ∧
    (llegada e bB ηB - llegada e bC ηC = (bC - bB) + (ηB - ηC)) ∧
    (llegada e bA ηA - llegada e bC ηC = (bC - bA) + (ηA - ηC)) ∧
    ((llegada e bA ηA - llegada e bB ηB) + (llegada e bB ηB - llegada e bC ηC) =
      llegada e bA ηA - llegada e bC ηC) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold llegada; ring)

/-- 2. Cotas de predicción para la tercera estación `C`: a partir de `A` con cota
`εA + εC`, y a partir del promedio ponderado de `A` y `B` con peso `0 ≤ α ≤ 1`
con cota `α * εA + (1 - α) * εB + εC`. -/
theorem cota_prediccion_tercera {e bA bB bC ηA ηB ηC εA εB εC : ℝ}
    (hA : |ηA| ≤ εA) (hB : |ηB| ≤ εB) (hC : |ηC| ≤ εC) :
    |(llegada e bA ηA + (bA - bC)) - llegada e bC ηC| ≤ εA + εC ∧
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      |(α * (llegada e bA ηA + bA - bC) + (1 - α) * (llegada e bB ηB + bB - bC)) -
        llegada e bC ηC| ≤ α * εA + (1 - α) * εB + εC := by
  obtain ⟨hAl, hAu⟩ := abs_le.mp hA
  obtain ⟨hBl, hBu⟩ := abs_le.mp hB
  obtain ⟨hCl, hCu⟩ := abs_le.mp hC
  constructor
  · have hdiff : (llegada e bA ηA + (bA - bC)) - llegada e bC ηC = ηA - ηC := by
      unfold llegada
      ring
    rw [hdiff, abs_le]
    exact ⟨by linarith, by linarith⟩
  · intro α hα0 hα1
    have hdiff :
        (α * (llegada e bA ηA + bA - bC) + (1 - α) * (llegada e bB ηB + bB - bC)) -
          llegada e bC ηC = α * ηA + (1 - α) * ηB - ηC := by
      unfold llegada
      ring
    rw [hdiff, abs_le]
    have h1l : α * (-εA) ≤ α * ηA := mul_le_mul_of_nonneg_left hAl hα0
    have h1u : α * ηA ≤ α * εA := mul_le_mul_of_nonneg_left hAu hα0
    have h2l : (1 - α) * (-εB) ≤ (1 - α) * ηB :=
      mul_le_mul_of_nonneg_left hBl (sub_nonneg.mpr hα1)
    have h2u : (1 - α) * ηB ≤ (1 - α) * εB :=
      mul_le_mul_of_nonneg_left hBu (sub_nonneg.mpr hα1)
    exact ⟨by linarith, by linarith⟩

/-- 3. Tres intervalos cerrados `[l₁, u₁]`, `[l₂, u₂]`, `[l₃, u₃]` comparten un instante
común `t` si y solo si el máximo de sus extremos inferiores no supera el mínimo de sus
extremos superiores. -/
theorem triple_intervalo_iff (l₁ u₁ l₂ u₂ l₃ u₃ : ℝ) :
    (∃ t : ℝ, (l₁ ≤ t ∧ t ≤ u₁) ∧ (l₂ ≤ t ∧ t ≤ u₂) ∧ (l₃ ≤ t ∧ t ≤ u₃)) ↔
    max (max l₁ l₂) l₃ ≤ min (min u₁ u₂) u₃ := by
  constructor
  · rintro ⟨t, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩⟩
    exact (max_le (max_le h1l h2l) h3l).trans (le_min (le_min h1u h2u) h3u)
  · intro h
    let t := max (max l₁ l₂) l₃
    have ht : max (max l₁ l₂) l₃ ≤ t := le_rfl
    rw [max_le_iff, max_le_iff] at ht
    rw [le_min_iff, le_min_iff] at h
    exact ⟨t, ⟨ht.1.1, h.1.1⟩, ⟨ht.1.2, h.1.2⟩, ⟨ht.2, h.2⟩⟩

/-- 4. Si existe algún par `(i, j)` con `u i < l j`, no existe instante común triple
y falla la condición minimax de intersección. -/
theorem disjuntos_niegan_triple (l u : Fin 3 → ℝ)
    (h : ∃ i j : Fin 3, u i < l j) :
    (¬ ∃ t : ℝ, (l 0 ≤ t ∧ t ≤ u 0) ∧ (l 1 ≤ t ∧ t ≤ u 1) ∧ (l 2 ≤ t ∧ t ≤ u 2)) ∧
    ¬ (max (max (l 0) (l 1)) (l 2) ≤ min (min (u 0) (u 1)) (u 2)) := by
  have hno : ¬ ∃ t : ℝ, (l 0 ≤ t ∧ t ≤ u 0) ∧ (l 1 ≤ t ∧ t ≤ u 1) ∧ (l 2 ≤ t ∧ t ≤ u 2) := by
    rcases h with ⟨i, j, hij⟩
    rintro ⟨t, h0, h1, h2⟩
    have hmem : ∀ k : Fin 3, l k ≤ t ∧ t ≤ u k := by
      intro k
      rcases k with ⟨_ | _ | _ | k, hk⟩
      · exact h0
      · exact h1
      · exact h2
      · omega
    have hi : t ≤ u i := (hmem i).2
    have hj : l j ≤ t := (hmem j).1
    linarith
  exact ⟨hno, fun hle => hno ((triple_intervalo_iff (l 0) (u 0) (l 1) (u 1) (l 2) (u 2)).mpr hle)⟩

/-! ## Bloque 2 · Propagación radial en Schwarzschild, primer fotón y retorno causal -/

/-- Coordenada tortuga exterior `r* = r + 2m ln(r - 2m)` en unidades geométricas `G = c = 1`. -/
def estrella (m r : ℝ) : ℝ := r + 2 * m * Real.log (r - 2 * m)

/-- Tiempo coordenado de vuelo de un fotón radial saliente desde `r` hasta `R`. -/
def demora_radial (m r R : ℝ) : ℝ := estrella m R - estrella m r

/-- Instante coordenado de llegada en el receptor a radio `R` tras emisión en `e`. -/
def t_llegada_radial (m r R e : ℝ) : ℝ := e + demora_radial m r R

/-- 5. Distinción entre cese en la fuente (`e_off`) y llegada de fotones ya en vuelo:
para `m > 0` y `2m < r < R`, un fotón radial saliente tarda `Δt > R - r > 0`, de modo
que fotones emitidos antes del apagado (`e_em < e_off`) con `e_em + Δt > e_off` llegan
después de `e_off` en la coordenada del receptor (y antes del frente de apagado). -/
theorem corte_simultaneo_con_fotones_en_vuelo (m r R e_off : ℝ)
    (hm : 0 < m) (hr : 2 * m < r) (hR : r < R) :
    (2 * m < R ∧ R - r < demora_radial m r R ∧ 0 < demora_radial m r R) ∧
    (∀ e_em : ℝ, e_em < e_off → e_off < e_em + demora_radial m r R →
      e_off < t_llegada_radial m r R e_em ∧
      t_llegada_radial m r R e_em < t_llegada_radial m r R e_off) ∧
    (∃ e_em : ℝ, e_em < e_off ∧
      e_off < t_llegada_radial m r R e_em ∧
      t_llegada_radial m r R e_em < t_llegada_radial m r R e_off) := by
  have hR2m : 2 * m < R := lt_trans hr hR
  have hlog : Real.log (r - 2 * m) < Real.log (R - 2 * m) :=
    Real.log_lt_log (sub_pos.mpr hr) (sub_lt_sub_right hR (2 * m))
  have hshapiro : R - r < demora_radial m r R := by
    unfold demora_radial estrella
    have hmul : 2 * m * Real.log (r - 2 * m) < 2 * m * Real.log (R - 2 * m) :=
      mul_lt_mul_of_pos_left hlog (by linarith)
    linarith
  have hdt_pos : 0 < demora_radial m r R := by linarith
  refine ⟨⟨hR2m, hshapiro, hdt_pos⟩, ?_, ?_⟩
  · intro e_em hlt harr
    unfold t_llegada_radial
    exact ⟨harr, by linarith⟩
  · refine ⟨e_off - demora_radial m r R / 2, by linarith, ?_, ?_⟩
    · unfold t_llegada_radial
      linarith
    · unfold t_llegada_radial
      linarith

/-- Historia interna de emisión junto con su registro local en las estaciones `A` y `B`. -/
structure HistoriaEmision (T : Type) where
  cese_en_primer_foton : Bool
  retraso_apagado : T
  primer_foton : T
  ventana_A : T × T
  ventana_B : T × T

/-- Observable local disponible: primer fotón `t_1` y ventanas locales en `A` y `B`. -/
structure ObservacionAB (T : Type) where
  primer_foton : T
  ventana_A : T × T
  ventana_B : T × T

/-- Proyección de una historia al observable local compartido por `A` y `B`. -/
def observar_local {T : Type} (h : HistoriaEmision T) : ObservacionAB T :=
  ⟨h.primer_foton, h.ventana_A, h.ventana_B⟩

/-- Historia 1: cese instantáneo atribuido al instante del primer fotón. -/
def H_cese_en_primer_foton {T : Type} (t_1 cero : T) (vA vB : T × T) : HistoriaEmision T :=
  ⟨true, cero, t_1, vA, vB⟩

/-- Historia 2: apagado ordinario con retraso finito pero misma observación local. -/
def H_apagado_ordinario_con_retraso {T : Type} (t_1 retraso : T) (vA vB : T × T) :
    HistoriaEmision T :=
  ⟨false, retraso, t_1, vA, vB⟩

/-- 6. Dos historias distintas (`H_cese_en_primer_foton` y `H_apagado_ordinario_con_retraso`)
producen exactamente el mismo primer fotón `t_1` y las mismas ventanas locales en `A` y `B`;
por tanto ningún clasificador (booleano ni proposicional) basado únicamente en esa
observación decide entre ambas historias. Demostración constructiva con 0 axiomas. -/
theorem primer_foton_no_identifica_cese_instantaneo {T : Type}
    (t_1 cero retraso : T) (vA vB : T × T) :
    let h₁ := H_cese_en_primer_foton t_1 cero vA vB
    let h₂ := H_apagado_ordinario_con_retraso t_1 retraso vA vB
    h₁.primer_foton = t_1 ∧
    h₂.primer_foton = t_1 ∧
    observar_local h₁ = observar_local h₂ ∧
    h₁.cese_en_primer_foton = true ∧
    h₂.cese_en_primer_foton = false ∧
    (¬ ∃ clasif : ObservacionAB T → Bool,
      clasif (observar_local h₁) = true ∧ clasif (observar_local h₂) = false) ∧
    (¬ ∃ clasif : ObservacionAB T → Prop,
      ∀ h : HistoriaEmision T, clasif (observar_local h) ↔ h.cese_en_primer_foton = true) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro ⟨clasif, hc1, hc2⟩
    have heq : true = false := hc1.symm.trans hc2
    cases heq
  · intro ⟨clasif, hcorr⟩
    have htrue : clasif (observar_local (H_cese_en_primer_foton t_1 cero vA vB)) :=
      (hcorr (H_cese_en_primer_foton t_1 cero vA vB)).mpr rfl
    have hfalse : (H_apagado_ordinario_con_retraso t_1 retraso vA vB).cese_en_primer_foton = true :=
      (hcorr (H_apagado_ordinario_con_retraso t_1 retraso vA vB)).mp htrue
    cases hfalse

/-- Forma métrica reescalada por `r` en carta retardada saliente de Schwarzschild. -/
def cono (m r du dr w : ℝ) : ℝ :=
  (2 * m - r) * du ^ 2 - 2 * r * du * dr + r * w

/-- Condición de vector causal dirigido al futuro en carta retardada saliente. -/
def causal (m r du dr w : ℝ) : Prop :=
  0 < r ∧ 0 ≤ du ∧ 0 ≤ w ∧ cono m r du dr w ≤ 0 ∧ (du = 0 → 0 < dr)

/-- Derivada de la coordenada nula avanzada `v = u + 2 r*` a lo largo de `(du, dr)`. -/
def avanzada (m r du dr : ℝ) : ℝ :=
  du + 2 * r * dr / (r - 2 * m)

/-- Coordenada nula avanzada `v = u + 2 estrella m r` en el exterior `r > 2m`. -/
def v_coord (m u r : ℝ) : ℝ :=
  u + 2 * estrella m r

/-- Tramo causal exterior de Schwarzschild que permanece en `r > 2m`. -/
def tramoExt (m : ℝ) (u r : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ Continuous u ∧ Continuous r ∧ (∀ t ∈ Set.Icc a b, 2 * m < r t) ∧
    ∀ t ∈ Set.Ioo a b, ∃ du dr w,
      HasDerivAt u du t ∧ HasDerivAt r dr t ∧ causal m (r t) du dr w

/-- 7. En el exterior de Schwarzschild (`m > 0`, `2m < r₀ < R`), el tiempo de ida y vuelta
`2 * (estrella m R - estrella m r₀)` supera estrictamente `2 * (R - r₀) > 0`; por tanto
cualquier apagado o respuesta en `R` atribuida al primer fotón con demora `u c - u a < 2 * (R - r₀)`
no puede provenir de ninguna cadena causal exterior `R → r₀ → R`. -/
theorem retorno_causal_bloquea_respuesta_instantanea (m r₀ R : ℝ)
    (hm : 0 < m) (hr : 2 * m < r₀) (hR : r₀ < R) :
    (0 < 2 * (R - r₀) ∧ 2 * (R - r₀) < 2 * (estrella m R - estrella m r₀)) ∧
    ∀ (u r : ℝ → ℝ) (a b c : ℝ),
      r a = R → r b = r₀ →
      u c - u a < 2 * (R - r₀) →
      ¬ (tramoExt m u r a b ∧ tramoExt m u r b c) := by
  have hlog : Real.log (r₀ - 2 * m) < Real.log (R - 2 * m) :=
    Real.log_lt_log (sub_pos.mpr hr) (sub_lt_sub_right hR (2 * m))
  have hret_gt : 2 * (R - r₀) < 2 * (estrella m R - estrella m r₀) := by
    unfold estrella
    have hmul : 2 * m * Real.log (r₀ - 2 * m) < 2 * m * Real.log (R - 2 * m) :=
      mul_lt_mul_of_pos_left hlog (by linarith)
    linarith
  have h2pos : 0 < 2 * (R - r₀) := by linarith
  have h_adv_nn : ∀ {rx du dr w : ℝ}, 2 * m < rx → causal m rx du dr w →
      0 ≤ avanzada m rx du dr := by
    intro rx du dr w he hc
    obtain ⟨hrx, hu, hw, hg, hz⟩ := hc
    have hd : 0 < rx - 2 * m := sub_pos.mpr he
    have ident : (rx - 2 * m) * avanzada m rx du dr = (rx - 2 * m) * du + 2 * rx * dr := by
      unfold avanzada
      rw [mul_add, mul_div_cancel₀ _ hd.ne']
    have aux : 0 ≤ (rx - 2 * m) * du + 2 * rx * dr := by
      rcases hu.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, zero_add]
        exact (mul_pos (by linarith) (hz h0.symm)).le
      · by_contra hno
        have hn : (rx - 2 * m) * du + 2 * rx * dr < 0 := lt_of_not_ge hno
        have h1 : du * ((rx - 2 * m) * du + 2 * rx * dr) < 0 := mul_neg_of_pos_of_neg hpos hn
        have heq : (rx - 2 * m) * du ^ 2 + 2 * rx * du * dr =
            du * ((rx - 2 * m) * du + 2 * rx * dr) := by ring
        have h2 : 0 ≤ rx * w := mul_nonneg hrx.le hw
        unfold cono at hg
        linarith
    by_contra hno
    have hneg : avanzada m rx du dr < 0 := lt_of_not_ge hno
    have hprod : (rx - 2 * m) * avanzada m rx du dr < 0 := mul_neg_of_pos_of_neg hd hneg
    linarith
  have h_deriv_v : ∀ {u r : ℝ → ℝ} {t du dr : ℝ},
      2 * m < r t → HasDerivAt u du t → HasDerivAt r dr t →
      HasDerivAt (fun x => v_coord m (u x) (r x)) (avanzada m (r t) du dr) t := by
    intro u r t du dr he hu hr'
    have hd : r t - 2 * m ≠ 0 := (sub_pos.mpr he).ne'
    have hl := (hr'.sub_const (2 * m)).log hd
    have hsum := hu.add ((hr'.add (hl.const_mul (2 * m))).const_mul 2)
    have iden : avanzada m (r t) du dr = du + 2 * (dr + 2 * m * (dr / (r t - 2 * m))) := by
      unfold avanzada
      field_simp [hd]
      ring
    rw [iden]
    exact hsum
  have h_orden : ∀ {u r : ℝ → ℝ} {p q : ℝ}, tramoExt m u r p q →
      u p ≤ u q ∧ v_coord m (u p) (r p) ≤ v_coord m (u q) (r q) := by
    intro u r p q htr
    obtain ⟨hpq, hu, hr', he, hc⟩ := htr
    have hderivs : ∀ x ∈ interior (Set.Icc p q), ∃ du dv,
        HasDerivAt u du x ∧
        HasDerivAt (fun t => v_coord m (u t) (r t)) dv x ∧
        0 ≤ du ∧ 0 ≤ dv := by
      rw [interior_Icc]
      intro x hx
      obtain ⟨du, dr, w, hdu, hdr, cf⟩ := hc x hx
      have r0 := he x ⟨hx.1.le, hx.2.le⟩
      exact ⟨du, _, hdu, h_deriv_v r0 hdu hdr, cf.2.1, h_adv_nn r0 cf⟩
    have hv : ContinuousOn (fun t => v_coord m (u t) (r t)) (Set.Icc p q) := by
      have hL : ContinuousOn (fun t => Real.log (r t - 2 * m)) (Set.Icc p q) :=
        (hr'.sub continuous_const).continuousOn.log fun t ht => (sub_pos.mpr (he t ht)).ne'
      exact hu.continuousOn.add (continuousOn_const.mul
        (hr'.continuousOn.add (continuousOn_const.mul hL)))
    have ip : p ∈ Set.Icc p q := ⟨le_rfl, hpq⟩
    have iq : q ∈ Set.Icc p q := ⟨hpq, le_rfl⟩
    constructor
    · apply monotoneOn_of_deriv_nonneg (convex_Icc p q) hu.continuousOn _ _ ip iq hpq
      · intro t ht
        obtain ⟨_, _, hd, _⟩ := hderivs t ht
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        obtain ⟨_, _, hd, _, hp', _⟩ := hderivs t ht
        rwa [hd.deriv]
    · apply monotoneOn_of_deriv_nonneg (convex_Icc p q) hv _ _ ip iq hpq
      · intro t ht
        obtain ⟨_, _, _, hd, _⟩ := hderivs t ht
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        obtain ⟨_, _, _, hd, _, hp'⟩ := hderivs t ht
        rwa [hd.deriv]
  refine ⟨⟨h2pos, hret_gt⟩, ?_⟩
  intro u r a b c hra hrb hfast
  rintro ⟨ida, vuelta⟩
  have h1 : v_coord m (u a) (r a) ≤ v_coord m (u b) (r b) := (h_orden ida).2
  have h2 : u b ≤ u c := (h_orden vuelta).1
  unfold v_coord at h1
  rw [hra, hrb] at h1
  linarith

/-! ## Bloque 3 · Obstrucciones observacionales y región antiatrapada -/

/-- Condición mínima de detección: visibilidad geométrica y emisión activa simultáneas. -/
def detectado (vis em : Prop) : Prop := vis ∧ em

/-- 8. Dos estados `(vis₁, em₁) = (True, False)` y `(vis₂, em₂) = (False, True)` no son
detectados, aunque en el segundo la emisión siga activa. Demostración con 0 axiomas. -/
theorem ocultacion_no_implica_apagado :
    ∃ vis₁ em₁ vis₂ em₂ : Prop,
      (vis₁ = True ∧ em₁ = False ∧ ¬ detectado vis₁ em₁) ∧
      (vis₂ = False ∧ em₂ = True ∧ ¬ detectado vis₂ em₂ ∧ em₂) :=
  ⟨True, False, False, True,
    ⟨rfl, rfl, fun h => h.2⟩,
    ⟨rfl, rfl, fun h => h.1, trivial⟩⟩

/-- 9. Con canales duro `H` y blando `S`, existe una transición `(H₁, S₁) → (H₂, S₂)`
con canales positivos donde `H` cae abruptamente (`H₂ < H₁ / 5`) y la dureza espectral
disminuye mientras el flujo total `H + S` permanece constante. -/
theorem ablandamiento_no_implica_cese_bolometrico :
    ∃ H₁ S₁ H₂ S₂ : ℝ,
      0 < H₁ ∧ 0 < S₁ ∧ 0 < H₂ ∧ 0 < S₂ ∧
      H₂ < H₁ / 5 ∧
      H₁ + S₁ = H₂ + S₂ ∧
      H₂ / (H₂ + S₂) < H₁ / (H₁ + S₁) := by
  refine ⟨10, 2, 1, 11, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Expansión nula saliente `θ₊ = 2 (U + S) / R`. -/
def theta_pos (R U S : ℝ) : ℝ := 2 * (U + S) / R

/-- Expansión nula entrante `θ₋ = 2 (U - S) / R`. -/
def theta_neg (R U S : ℝ) : ℝ := 2 * (U - S) / R

/-- Estado geométrico parametrizado por `(R, C, U, S)` junto con un observable exterior `t_off`. -/
structure EstadoExterior where
  R : ℝ
  C : ℝ
  U : ℝ
  S : ℝ
  t_off : ℝ

/-- Condición de esfera antiatrapada: ambas expansiones nulas estrictamente positivas. -/
def es_antiatrapada (e : EstadoExterior) : Prop :=
  0 < theta_pos e.R e.U e.S ∧ 0 < theta_neg e.R e.U e.S

/-- 10. Bajo `U² - S² = C - 1` con `R > 0`, existen dos estados con un mismo observable
exterior `t_off`: uno antiatrapado (`C₁ > 1, U₁ > 0`, `θ₊ > 0 ∧ θ₋ > 0`) y otro ordinario
(`0 < C₂ < 1`, signos opuestos `θ₊ > 0 ∧ θ₋ < 0`). Ninguna regla basada únicamente en
`t_off` decide la condición antiatrapada. -/
theorem corte_exterior_no_determina_antiatrapada (R t_off : ℝ) (hR : 0 < R) :
    (∃ e₁ e₂ : EstadoExterior,
      e₁.R = R ∧ e₂.R = R ∧
      e₁.U ^ 2 - e₁.S ^ 2 = e₁.C - 1 ∧
      e₂.U ^ 2 - e₂.S ^ 2 = e₂.C - 1 ∧
      1 < e₁.C ∧ 0 < e₁.U ∧ es_antiatrapada e₁ ∧
      0 < e₂.C ∧ e₂.C < 1 ∧
      0 < theta_pos e₂.R e₂.U e₂.S ∧ theta_neg e₂.R e₂.U e₂.S < 0 ∧
      ¬ es_antiatrapada e₂ ∧
      e₁.t_off = t_off ∧ e₂.t_off = t_off) ∧
    ¬ ∃ regla : ℝ → Prop,
      ∀ e : EstadoExterior,
        0 < e.R → e.U ^ 2 - e.S ^ 2 = e.C - 1 →
        (regla e.t_off ↔ es_antiatrapada e) := by
  let e₁ : EstadoExterior := ⟨R, 2, 1, 0, t_off⟩
  let e₂ : EstadoExterior := ⟨R, 18 / 25, 3 / 5, 4 / 5, t_off⟩
  have he₁_eq : e₁.U ^ 2 - e₁.S ^ 2 = e₁.C - 1 := by norm_num [e₁]
  have he₂_eq : e₂.U ^ 2 - e₂.S ^ 2 = e₂.C - 1 := by norm_num [e₂]
  have he₁_anti : es_antiatrapada e₁ := by
    unfold es_antiatrapada theta_pos theta_neg
    refine ⟨div_pos (by norm_num [e₁]) hR, div_pos (by norm_num [e₁]) hR⟩
  have he₂_tp : 0 < theta_pos e₂.R e₂.U e₂.S := by
    unfold theta_pos
    exact div_pos (by norm_num [e₂]) hR
  have he₂_tm : theta_neg e₂.R e₂.U e₂.S < 0 := by
    unfold theta_neg
    exact div_neg_of_neg_of_pos (by norm_num [e₂]) hR
  have he₂_not_anti : ¬ es_antiatrapada e₂ := by
    rintro ⟨_, hm⟩
    linarith
  refine ⟨⟨e₁, e₂, rfl, rfl, he₁_eq, he₂_eq, by norm_num [e₁], by norm_num [e₁],
    he₁_anti, by norm_num [e₂], by norm_num [e₂], he₂_tp, he₂_tm, he₂_not_anti,
    rfl, rfl⟩, ?_⟩
  rintro ⟨regla, hregla⟩
  have hr1 : regla t_off := (hregla e₁ hR he₁_eq).mpr he₁_anti
  have hr2 : es_antiatrapada e₂ := (hregla e₂ hR he₂_eq).mp hr1
  exact he₂_not_anti hr2

/-- 11. Equivalencia algebraica de Misner–Sharp / Hayward para región antiatrapada:
para `R > 0` y `U² - S² = C - 1`, ambas expansiones nulas son positivas si y solo si
la compacidad supera `1` y `U > 0`. -/
theorem antiatrapada_equiv_compacidad_positiva (R C U S : ℝ)
    (hR : 0 < R) (hUS : U ^ 2 - S ^ 2 = C - 1) :
    (0 < theta_pos R U S ∧ 0 < theta_neg R U S) ↔ (1 < C ∧ 0 < U) := by
  unfold theta_pos theta_neg
  constructor
  · rintro ⟨hp, hm⟩
    have h1 : 0 < U + S := by
      have := (lt_div_iff₀ hR).mp hp
      linarith
    have h2 : 0 < U - S := by
      have := (lt_div_iff₀ hR).mp hm
      linarith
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
    exact ⟨div_pos (by linarith) hR, div_pos (by linarith) hR⟩

/-! ## Auditoría completa de axiomas (`#print axioms`) -/

#print axioms cancela_emision_triple
#print axioms cota_prediccion_tercera
#print axioms triple_intervalo_iff
#print axioms disjuntos_niegan_triple
#print axioms corte_simultaneo_con_fotones_en_vuelo
#print axioms primer_foton_no_identifica_cese_instantaneo
#print axioms retorno_causal_bloquea_respuesta_instantanea
#print axioms ocultacion_no_implica_apagado
#print axioms ablandamiento_no_implica_cese_bolometrico
#print axioms corte_exterior_no_determina_antiatrapada
#print axioms antiatrapada_equiv_compacidad_positiva

end CorteTriple
end
