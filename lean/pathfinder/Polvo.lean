import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Identidades del modelo Lemaître–Tolman–Bondi con E = 0,
masa x³/2 y factor a³ = 3t/2 + x^16/(1+x^16).
Este archivo comprueba relaciones algebraicas entre los valores del
campo y sus derivadas. El cálculo de las derivadas se repite por separado.
-/
noncomputable section
namespace Vida.Meta.Polvo
def A (t x : ℝ) := 3*t/2 + x^16/(1+x^16)
def Ax (x : ℝ) := 16*x^15/(1+x^16)^2
def radio (x a : ℝ) := x*a^2
def U (x a : ℝ) := x/a
def Rx (x a : ℝ) := a^2+2*x*Ax x/(3*a)
def Ut (x a : ℝ) := -x/(2*a^4)
def Ux (x a : ℝ) := 1/a-x*Ax x/(3*a^4)
def weyl (x a : ℝ) := -1/(2*a^6)+1/(2*a^4*Rx x a)
def thetaMas (x a : ℝ) := 2*(U x a+1)/(radio x a)
def thetaMenos (x a : ℝ) := 2*(U x a-1)/(radio x a)
def cambio (x a : ℝ) := 2*(Ut x a + Ux x a / Rx x a)/(radio x a)

theorem radio_y_velocidad {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    0 < radio x a ∧ 0 < U x a ∧ 0 < Rx x a := by
  have hr : 0 < 1+x^16 := by linarith [pow_pos hx 16]
  have hq : 0 < Ax x :=
    div_pos (mul_pos (by norm_num) (pow_pos hx _)) (pow_pos hr _)
  exact ⟨mul_pos hx (pow_pos ha _),div_pos hx ha,
    add_pos (pow_pos ha _) (div_pos (mul_pos (mul_pos (by norm_num) hx) hq)
      (mul_pos (by norm_num) ha))⟩

theorem energia {x a : ℝ} (ha : 0 < a) :
    (U x a)^2 * radio x a = 2*(x^3/2) := by
  unfold U radio
  field_simp

theorem datos_de_frontera :
    A (1/3) 1 = 1 ∧ radio 1 1 = 1 ∧ U 1 1 = 1 ∧ Rx 1 1 = 11/3 ∧
    Ut 1 1 = -1/2 ∧ Ux 1 1 = -1/3 ∧ thetaMas 1 1 = 4 ∧ thetaMenos 1 1 = 0 ∧
    cambio 1 1 = -13/11 ∧ weyl 1 1 = -4/11 := by
  norm_num [A,radio,U,Rx,Ut,Ux,Ax,thetaMas,thetaMenos,cambio,weyl]

/-- El mismo conjunto de pruebas locales puede darse mientras la rama
está en expansión en cada capa de radio positivo. -/
theorem no_exige_colapso :
    (thetaMas 1 1 > 0 ∧ thetaMenos 1 1 = 0 ∧ cambio 1 1 < 0 ∧ weyl 1 1 ≠ 0) ∧
    ¬ ∃ x a : ℝ, 0 < x ∧ 0 < a ∧ U x a < 0 := by
  refine ⟨by norm_num [thetaMas, thetaMenos, cambio,weyl,U,Ut,Ux,Ax,Rx,radio],?_⟩
  rintro ⟨x,a,hx,ha,neg⟩
  exact (not_lt_of_ge (radio_y_velocidad hx ha).2.1.le) neg

/-- Signo de U³ − 1 tras despejar el denominador positivo en t = 1/3. -/
def criterio (x : ℝ) := 2*x^3*(1+x^16)-(1+3*x^16)

theorem criterio_real {x a : ℝ} (ha : 0 < a) (h : a^3 = A (1/3) x) :
    criterio x = 2*(1+x^16)*a^3*((U x a)^3-1) := by
  have hq : 0 < 1+x^16 := by
    have hv : x^16 = (x^8)^2 := by ring
    linarith [sq_nonneg (x^8)]
  have h1 : a^3*((U x a)^3-1) = x^3 - a^3 := by
    unfold U
    field_simp
  rw [mul_assoc, h1, h]
  unfold criterio A
  field_simp
  ring

theorem signos_radiales :
    criterio (4/5) < 0 ∧ 0 < criterio (9/10) ∧ criterio 1 = 0 ∧
    criterio (26/25) < 0 ∧ 0 < criterio (6/5) := by
  norm_num [criterio]

theorem contraste_dos_bandas {a b c x k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hx : 0 < x) (hk : 0 < k) :
    k * (c / (k*b*x))^2 / (c / (k*a*x^2)) = a*c/b^2 := by
  field_simp
end Vida.Meta.Polvo
end

#print axioms Vida.Meta.Polvo.radio_y_velocidad
#print axioms Vida.Meta.Polvo.energia
#print axioms Vida.Meta.Polvo.datos_de_frontera
#print axioms Vida.Meta.Polvo.no_exige_colapso
#print axioms Vida.Meta.Polvo.criterio_real
#print axioms Vida.Meta.Polvo.signos_radiales
#print axioms Vida.Meta.Polvo.contraste_dos_bandas
