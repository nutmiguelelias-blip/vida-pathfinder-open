import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Modelo clásico de Vaidya saliente, en unidades G=c=1.
La carta es (u,r) con r>0 y u retardado. m es la masa geométrica.
Se comprueba la barrera causal y un testigo interior que puede
enviar luz arbitrariamente lejos. No se supone que una fuente
de telescopio cumpla la métrica.
-/
noncomputable section
namespace Vida.Quantum.Blanca
open Set

/-- El valor es r veces g(X,X), con w la contribución angular no negativa. -/
def cono (m r du dr w : ℝ) : ℝ :=
  (2*m-r)*du^2 - 2*r*du*dr + r*w

/-- Elección del futuro. El caso du=0 contiene los rayos radiales salientes. -/
def causal (m r du dr w : ℝ) : Prop :=
  0 < r ∧ 0 ≤ du ∧ 0 ≤ w ∧ cono m r du dr w ≤ 0 ∧ (du = 0 → 0 < dr)

/-- Tasa para el normal radial saliente l = ∂r. -/
def exterior (r : ℝ) : ℝ := 2/r

/-- Tasa para n = ∂u + (2m-r)/(2r) ∂r, con l·n = -1. -/
def interiorLuz (m r : ℝ) : ℝ := (2*m-r)/r^2

theorem nulo_sale (m r : ℝ) (hr : 0 < r) :
    causal m r 0 1 0 ∧ cono m r 0 1 0 = 0 := by
  have eq : cono m r 0 1 0 = 0 := by unfold cono; ring
  exact ⟨⟨hr,le_rfl,le_rfl,eq.le,fun _ => zero_lt_one⟩,eq⟩

theorem nulo_segundo (m r : ℝ) (hr : 0 < r) :
    cono m r 1 ((2*m-r)/(2*r)) 0 = 0 := by
  have h : 0 < 2*r := by linarith
  have e := mul_div_cancel₀ (2*m-r) h.ne'
  unfold cono
  rw [mul_one,one_pow]
  linarith

theorem dos_expansiones (m r : ℝ) (hr : 0 < r) :
    (0 < exterior r ∧ 0 < interiorLuz m r) ↔ r < 2*m := by
  have h : 0 < r^2 := pow_pos hr 2
  unfold exterior interiorLuz
  constructor
  · rintro ⟨_,hv⟩
    have h0 := (lt_div_iff₀ h).mp hv
    linarith
  · intro hi
    exact ⟨div_pos (by norm_num) hr,div_pos (by linarith) h⟩

theorem radio_crece {m r du dr w : ℝ} (hi : r < 2*m) (hc : causal m r du dr w) :
    0 < dr := by
  obtain ⟨hr, hu, hw, hg, h0⟩ := hc
  rcases hu.eq_or_lt with hz | hp
  · exact h0 hz.symm
  · unfold cono at hg
    by_contra hno
    have ht : 0 < (2*m-r)*du^2 := mul_pos (by linarith) (pow_pos hp 2)
    have h2 : 0 < 2*r*du := mul_pos (by linarith) hp
    have h3 := mul_nonpos_of_nonneg_of_nonpos h2.le (le_of_not_gt hno)
    have h4 := mul_nonneg hr.le hw
    linarith

/-- Si h no disminuye donde es negativa, no cruza desde un valor no negativo.
La prueba usa el último punto no negativo, incluso si la derivada en la
frontera se anula. -/
theorem no_cruza {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : Continuous h) (ha : 0 ≤ h a)
    (hd : ∀ t ∈ Ioo a b, h t < 0 → DifferentiableAt ℝ h t ∧ 0 ≤ deriv h t) :
    0 ≤ h b := by
  let s := Icc a b ∩ h ⁻¹' Ici 0
  have hcomp : IsCompact s :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hc)
  have ne : s.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  obtain ⟨x,hx,hmax⟩ := hcomp.exists_isGreatest ne
  have hxb : x ≤ b := hx.1.2
  have prev : ∀ t ∈ interior (Icc x b),
      DifferentiableAt ℝ h t ∧ 0 ≤ deriv h t := by
    rw [interior_Icc]
    intro t ht
    have hat := lt_of_le_of_lt hx.1.1 ht.1
    apply hd t ⟨hat,ht.2⟩
    by_contra hno
    have hmem : t ∈ s := ⟨⟨hat.le,ht.2.le⟩,le_of_not_gt hno⟩
    exact (not_le_of_gt ht.1) (hmax hmem)
  have hm : MonotoneOn h (Icc x b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc x b) hc.continuousOn
      (fun t ht => (prev t ht).1.differentiableWithinAt)
      (fun t ht => (prev t ht).2)
  exact le_trans (show 0 ≤ h x from hx.2)
    (hm ⟨le_rfl,hxb⟩ ⟨hxb,le_rfl⟩ hxb)

/-- Hipótesis sobre un tramo, con M = m ∘ u, no una función de masa arbitraria
elegida después de la predicción. La desigualdad dM ≤ 0 es esencial. -/
def tramo (r M : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ Continuous r ∧ Continuous M ∧
    ∀ t ∈ Ioo a b, ∃ du dr dm w : ℝ,
      HasDerivAt r dr t ∧ HasDerivAt M dm t ∧ dm ≤ 0 ∧
        causal (M t) (r t) du dr w

theorem no_entra {r M : ℝ → ℝ} {a b : ℝ} (hc : tramo r M a b)
    (ha : 2*M a ≤ r a) : 2*M b ≤ r b := by
  obtain ⟨hab,hr,hm,hcam⟩ := hc
  have h0 : 0 ≤ (fun t => r t - 2*M t) b := by
    apply no_cruza hab (hr.sub (continuous_const.mul hm)) (sub_nonneg.mpr ha)
    intro t ht hn
    obtain ⟨du,dr,dm,w,hrd,hmd,hneg,hca⟩ := hcam t ht
    have hi : r t < 2*M t := sub_neg.mp hn
    have hpos := radio_crece hi hca
    have hd := hrd.sub (hmd.const_mul 2)
    have hv : 0 ≤ deriv (r - fun y => 2 * M y) t := by
      rw [hd.deriv]
      linarith
    exact ⟨hd.differentiableAt, hv⟩
  exact sub_nonneg.mp h0

theorem sin_pasado_exterior {r M : ℝ → ℝ} {a b tope : ℝ}
    (hc : tramo r M a b) (hm : M a ≤ tope)
    (hb : r b < 2*M b) : r a < 2*tope := by
  by_contra h
  exact (not_le_of_gt hb) (no_entra hc (by linarith))

/-- El rayo u constante tiene derivadas du = 0 y dr = 1. -/
theorem llega_a_cualquier_radio (m r R : ℝ) (hr : 0 < r) (hR : r < R) :
    ∃ T : ℝ, 0 < T ∧ r + T = R ∧
      ∀ t ∈ Icc (0:ℝ) T, causal m (r+t) 0 1 0 ∧ cono m (r+t) 0 1 0 = 0 := by
  refine ⟨R-r, sub_pos.mpr hR, by ring, ?_⟩
  intro t ht
  exact nulo_sale m (r+t) (by linarith [ht.1])

/-- En la solución con m = 1 hay un punto de radio 1 con los dos signos,
salida radial a todo radio mayor y sin acceso desde un radio exterior. -/
theorem testigo_blanco :
    (0 < exterior 1 ∧ 0 < interiorLuz 1 1) ∧
    (∀ R : ℝ, 1 < R → ∃ T : ℝ, 0 < T ∧ 1 + T = R ∧
      ∀ t ∈ Icc (0:ℝ) T, causal 1 (1+t) 0 1 0 ∧ cono 1 (1+t) 0 1 0 = 0) ∧
    (∀ (r : ℝ → ℝ) (a b : ℝ), tramo r (fun _ => 1) a b →
      2 ≤ r a → r b ≠ 1) := by
  refine ⟨by norm_num [exterior,interiorLuz], ?_, ?_⟩
  · intro R hR
    exact llega_a_cualquier_radio 1 1 R zero_lt_one hR
  · intro r a b hc h
    have hh : 2*(1:ℝ) ≤ r b := no_entra hc (by norm_num; exact h)
    linarith

end Vida.Quantum.Blanca
end

#print axioms Vida.Quantum.Blanca.nulo_sale
#print axioms Vida.Quantum.Blanca.nulo_segundo
#print axioms Vida.Quantum.Blanca.dos_expansiones
#print axioms Vida.Quantum.Blanca.radio_crece
#print axioms Vida.Quantum.Blanca.no_cruza
#print axioms Vida.Quantum.Blanca.no_entra
#print axioms Vida.Quantum.Blanca.sin_pasado_exterior
#print axioms Vida.Quantum.Blanca.llega_a_cualquier_radio
#print axioms Vida.Quantum.Blanca.testigo_blanco
