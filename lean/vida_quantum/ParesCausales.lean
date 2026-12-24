import RegionBlanca
import Mathlib.Tactic.FieldSimp

/-!
Par de geometrías con masa constante. Se usa la carta retardada de
RegionBlanca y su análoga avanzada. La equivalencia solo se afirma en
el exterior abierto r > 2m. Las dos extensiones que consideramos tienen
comportamiento opuesto en sus interiores. Un dato exterior sin información
sobre la frontera no selecciona una extensión.
-/
noncomputable section
namespace Vida.Quantum.Par
open Blanca Set

/-- En la carta avanzada cambia el signo del término cruzado. -/
def futuraNegra (m r dv dr w : ℝ) : Prop := causal m r dv (-dr) w

def avanzada (m r du dr : ℝ) : ℝ := du + 2*r*dr/(r-2*m)

/-- El cambio local de las componentes es invertible donde se aplica. -/
theorem invertir (m r du dr : ℝ) :
    avanzada m r (avanzada m r du dr) (-dr) = du := by
  unfold avanzada
  ring

/-- Mismo producto métrico multiplicado por r en ambos mapas. -/
theorem forma_exterior {m r : ℝ} (he : 2*m < r) (du dr w : ℝ) :
    cono m r (avanzada m r du dr) (-dr) w = cono m r du dr w := by
  have hd : r-2*m ≠ 0 := (sub_pos.mpr he).ne'
  unfold cono avanzada
  field_simp
  ring

/-- La elección de futuro también se conserva. La igualdad de una forma
cuadrática por sí sola no distingue el futuro del pasado. -/
theorem cambia_futuro {m r du dr w : ℝ}
    (he : 2*m < r) (hc : causal m r du dr w) :
    futuraNegra m r (avanzada m r du dr) dr w := by
  obtain ⟨hr,hu,hw,hg,hz⟩ := hc
  have hd : 0 < r-2*m := sub_pos.mpr he
  have ident : (r-2*m) * avanzada m r du dr = (r-2*m)*du + 2*r*dr := by
    unfold avanzada
    rw [mul_add, mul_div_cancel₀ _ hd.ne']
  have hh : cono m r (avanzada m r du dr) (-dr) w ≤ 0 := by
    rw [forma_exterior he]
    exact hg
  have aux : 0 ≤ (r-2*m)*du + 2*r*dr := by
    rcases hu.eq_or_lt with h | h
    · rw [← h, mul_zero, zero_add]
      exact (mul_pos (by linarith) (hz h.symm)).le
    · by_contra! hn
      have h1 := mul_neg_of_pos_of_neg h hn
      have h2 := mul_nonneg hr.le hw
      unfold cono at hg
      linarith
  have hv : 0 ≤ avanzada m r du dr := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg hd h]
  refine ⟨hr,hv,hw,hh,?_⟩
  intro h
  rw [h,mul_zero] at ident
  rcases hu.eq_or_lt with z | z
  · have hpos := mul_pos (show 0 < 2*r by linarith) (hz z.symm)
    rw [← z,mul_zero] at ident
    linarith
  · by_contra! hno
    linarith [mul_pos hd z, mul_nonneg (show 0 ≤ 2*r by linarith) (show 0 ≤ dr by linarith)]

theorem futuro_exterior {m r : ℝ} (he : 2*m < r) (du dr w : ℝ) :
    causal m r du dr w ↔ futuraNegra m r (avanzada m r du dr) dr w := by
  constructor
  · exact cambia_futuro he
  · intro h
    have a := cambia_futuro (dr := -dr) he h
    unfold futuraNegra at a
    rw [invertir,neg_neg] at a
    exact a

/-- Los signos de la variación del radio en el interior son opuestos. -/
theorem sentidos_opuestos {m r du dv dr₁ dr₂ w₁ w₂ : ℝ}
    (hi : r < 2*m) (h₁ : causal m r du dr₁ w₁)
    (h₂ : futuraNegra m r dv dr₂ w₂) : 0 < dr₁ ∧ dr₂ < 0 := by
  exact ⟨radio_crece hi h₁,neg_pos.mp (radio_crece hi h₂)⟩

/-- En el interior avanzado, una trayectoria causal no llega al
exterior. Se invierte el parámetro del tramo, no la medición. -/
theorem no_sale {m a b : ℝ} {r : ℝ → ℝ} (hab : a ≤ b) (hr : Continuous r)
    (cam : ∀ t ∈ Ioo a b, ∃ dv dr w, HasDerivAt r dr t ∧ futuraNegra m (r t) dv dr w)
    (hi : r a < 2*m) : r b < 2*m := by
  let rev : ℝ → ℝ := fun t => a+b-t
  have ha : rev a = b := by unfold rev; ring
  have hb : rev b = a := by unfold rev; ring
  have paso : tramo (r ∘ rev) (fun _ => m) a b := by
    refine ⟨hab, hr.comp (continuous_const.sub continuous_id), continuous_const, ?_⟩
    intro t ht
    have ht' : rev t ∈ Ioo a b := by
      unfold rev
      exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
    obtain ⟨dv,dr,w,hdr,hc⟩ := cam (rev t) ht'
    have hd : HasDerivAt rev (-1) t := by
      simpa [rev] using (hasDerivAt_id' t).const_sub (a+b)
    refine ⟨dv,-dr,0,w,?_,hasDerivAt_const t m,le_rfl,hc⟩
    simpa using hdr.comp t hd
  by_contra! h
  have hh := no_entra paso (by simpa [Function.comp_apply,ha] using h)
  rw [Function.comp_apply,hb] at hh
  exact (not_le_of_gt hi) hh

/-- Un registro construido solo a partir del valor del cono en cada
evento exterior coincide tras el cambio. No se presupone que las
condiciones iniciales de la materia o del campo sean las mismas. -/
theorem mismo_registro {I : Type} (m : ℝ) (r du dr w : I → ℝ)
    (he : ∀ i, 2*m < r i) :
    (fun i => cono m (r i) (avanzada m (r i) (du i) (dr i)) (-(dr i)) (w i)) =
    (fun i => cono m (r i) (du i) (dr i) (w i)) := by
  funext i
  exact forma_exterior (he i) _ _ _

/-- Un dato idéntico no admite dos etiquetas distintas del mismo juez.
Aplicable al ejemplo exterior y a dos historias del primer clic. -/
theorem sin_clasificador {D : Type} {x y : D} (h : x = y) :
    ¬ ∃ juez : D → Bool, juez x = true ∧ juez y = false := by
  rintro ⟨j,h₁,h₂⟩
  rw [h,h₂] at h₁
  cases h₁
end Vida.Quantum.Par
end

#print axioms Vida.Quantum.Par.invertir
#print axioms Vida.Quantum.Par.forma_exterior
#print axioms Vida.Quantum.Par.cambia_futuro
#print axioms Vida.Quantum.Par.futuro_exterior
#print axioms Vida.Quantum.Par.sentidos_opuestos
#print axioms Vida.Quantum.Par.no_sale
#print axioms Vida.Quantum.Par.mismo_registro
#print axioms Vida.Quantum.Par.sin_clasificador
