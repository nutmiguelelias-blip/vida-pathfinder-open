import ParesCausales
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Tiempo mínimo de una respuesta en el exterior de Schwarzschild.
Las coordenadas u y v son retardada y avanzada. Si R es fijo, la
diferencia entre instantes u en R coincide con la diferencia de tiempo
de Schwarzschild. Los relojes propios requieren el factor de conversión.
La unidad de longitud dentro del logaritmo es fija. Solo se usan diferencias.
-/
noncomputable section
namespace Vida.Quantum.Eco
open Blanca Par Set

def estrella (m r : ℝ) : ℝ := r + 2*m*Real.log (r-2*m)
def v (m u r : ℝ) : ℝ := u + 2*estrella m r

/-- Tramo causal que permanece en la región exterior. -/
def tramoExt (m : ℝ) (u r : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ Continuous u ∧ Continuous r ∧ (∀ t ∈ Icc a b, 2*m < r t) ∧
    ∀ t ∈ Ioo a b, ∃ du dr w,
      HasDerivAt u du t ∧ HasDerivAt r dr t ∧ causal m (r t) du dr w

theorem derivada_v {m t du dr : ℝ} {u r : ℝ → ℝ}
    (he : 2*m < r t) (hu : HasDerivAt u du t) (hr : HasDerivAt r dr t) :
    HasDerivAt (fun x => v m (u x) (r x)) (avanzada m (r t) du dr) t := by
  have hd : r t - 2*m ≠ 0 := (sub_pos.mpr he).ne'
  have hl := (hr.sub_const (2*m)).log hd
  have H := hu.add ((hr.add (hl.const_mul (2*m))).const_mul 2)
  have iden : avanzada m (r t) du dr = du + 2*(dr + 2*m*(dr/(r t-2*m))) := by
    unfold avanzada
    field_simp
    ring
  rw [iden]
  exact H

/-- Ambas coordenadas de luz son no decrecientes en cada tramo. -/
theorem orden_luz {m a b : ℝ} {u r : ℝ → ℝ} (h : tramoExt m u r a b) :
    u a ≤ u b ∧ v m (u a) (r a) ≤ v m (u b) (r b) := by
  obtain ⟨hab,hu,hr,he,hc⟩ := h
  have H : ∀ x ∈ interior (Icc a b), ∃ du dv, HasDerivAt u du x ∧
      HasDerivAt (fun t => v m (u t) (r t)) dv x ∧ 0 ≤ du ∧ 0 ≤ dv := by
    rw [interior_Icc]
    intro x hx
    obtain ⟨du,dr,w,hdu,hdr,cf⟩ := hc x hx
    have r0 := he x ⟨hx.1.le,hx.2.le⟩
    exact ⟨du,_,hdu,derivada_v r0 hdu hdr,cf.2.1,(cambia_futuro r0 cf).2.1⟩
  have hv : ContinuousOn (fun t => v m (u t) (r t)) (Icc a b) := by
    have L : ContinuousOn (fun t => Real.log (r t - 2*m)) (Icc a b) :=
      (hr.sub continuous_const).continuousOn.log fun t ht => (sub_pos.mpr (he t ht)).ne'
    exact hu.continuousOn.add (continuousOn_const.mul
      (hr.continuousOn.add (continuousOn_const.mul L)))
  have ia : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have ib : b ∈ Icc a b := ⟨hab,le_rfl⟩
  constructor
  · apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hu.continuousOn _ _ ia ib hab
    · intro t ht
      obtain ⟨_,_,hd,_⟩ := H t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_,_,hd,_,hp,_⟩ := H t ht
      rwa [hd.deriv]
  · apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hv _ _ ia ib hab
    · intro t ht
      obtain ⟨_,_,_,hd,_⟩ := H t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_,_,_,hd,_,hp⟩ := H t ht
      rwa [hd.deriv]

/-- Un detector en R solo puede recibir una respuesta del radio r b
tras el recorrido de ida y vuelta. No se supone movimiento puramente radial. -/
theorem viaje_redondo {m a b c : ℝ} {u r : ℝ → ℝ}
    (ida : tramoExt m u r a b) (vuelta : tramoExt m u r b c) :
    2*(estrella m (r a)-estrella m (r b)) ≤ u c-u a := by
  have h := (orden_luz ida).2
  have hh := (orden_luz vuelta).1
  unfold v at h
  linarith

theorem logaritmo_del_retorno {m R r : ℝ} (h : 2*m < r) (hr : r < R) :
    2*(estrella m R-estrella m r) =
      2*(R-r) + 4*m*Real.log ((R-2*m)/(r-2*m)) := by
  unfold estrella
  rw [Real.log_div (sub_pos.mpr (h.trans hr)).ne' (sub_pos.mpr h).ne']
  ring

theorem demora_adicional {m R r : ℝ} (hm : 0 < m) (h : 2*m < r) (hr : r < R) :
    2*(R-r) < 2*(estrella m R-estrella m r) := by
  have hl := Real.log_lt_log (sub_pos.mpr h) (sub_lt_sub_right hr (2*m))
  unfold estrella
  linarith [mul_lt_mul_of_pos_left hl hm]

/-- Para un reloj a radio fijo, un supuesto efecto que vuelve antes
del límite no provino de una cadena causal con esas premisas. -/
theorem antes_del_eco {m a b c : ℝ} {u r : ℝ → ℝ}
    (temprano : u c - u a < 2*(estrella m (r a)-estrella m (r b))) :
    ¬ (tramoExt m u r a b ∧ tramoExt m u r b c) := by
  rintro ⟨i,f⟩
  exact (not_le_of_gt temprano) (viaje_redondo i f)
end Vida.Quantum.Eco
end

#print axioms Vida.Quantum.Eco.derivada_v
#print axioms Vida.Quantum.Eco.orden_luz
#print axioms Vida.Quantum.Eco.viaje_redondo
#print axioms Vida.Quantum.Eco.logaritmo_del_retorno
#print axioms Vida.Quantum.Eco.demora_adicional
#print axioms Vida.Quantum.Eco.antes_del_eco
