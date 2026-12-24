import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Cota operativa para la hipótesis de extinción al primer registro de señal.
Los experimentos comparten preparación. No se filtran los ensayos sin clic.
No se afirma que un experimento del cielo mida todas estas variables.
-/
noncomputable section
namespace Vida.Quantum.Clic

/-- p es la probabilidad de al menos un clic de la fuente.
    s1 y s0 son las supervivencias entre los ensayos con clic y sin él. -/
def total (p s1 s0 : ℝ) : ℝ := p*s1 + (1-p)*s0

/-- f es desaparición de referencia. e acota cuánto puede depender la
    estadística remota del ajuste. El resultado admite e=0. -/
theorem cota_desaparicion {p s1 s0 f e : ℝ}
    (hp : p ≤ 1) (hs : s0 ≤ 1)
    (localidad : 1 - f - e ≤ total p s1 s0) :
    p*(1-s1) ≤ f + e := by
  have h := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hs)
  unfold total at localidad
  linarith

theorem extincion_total_exige {p s0 f e : ℝ}
    (hp : p ≤ 1) (hs : s0 ≤ 1)
    (localidad : 1 - f - e ≤ total p 0 s0) :
    p ≤ f + e := by
  simpa using cota_desaparicion hp hs localidad

theorem imposible_con_margen {p s0 f e pMin fMax : ℝ}
    (hp : p ≤ 1) (hs : s0 ≤ 1) (piso : pMin ≤ p)
    (techo : f ≤ fMax) (separacion : fMax + e < pMin) :
    ¬ (1 - f - e ≤ total p 0 s0) := by
  intro h
  linarith [extincion_total_exige hp hs h]

theorem supervivencia_minima {p s1 s0 f e : ℝ}
    (hp : p ≤ 1) (h0 : 0 < p) (hs : s0 ≤ 1)
    (localidad : 1 - f - e ≤ total p s1 s0) :
    1 - (f+e)/p ≤ s1 := by
  have h := cota_desaparicion hp hs localidad
  have w : 1-s1 ≤ (f+e)/p := (le_div_iff₀ h0).mpr (by linarith)
  linarith

-- La cota es alcanzable estadísticamente sin causar nada a distancia.
-- En una fracción p ya estaba programado emitir y perder la excitación.
theorem caso_indistinguible {p f : ℝ} (hp : p < 1)
    (hpf : p ≤ f) (hf : f ≤ 1) :
    ∃ s0 : ℝ, 0 ≤ s0 ∧ s0 ≤ 1 ∧ total p 0 s0 = 1-f := by
  have h : 0 < 1-p := by linarith
  refine ⟨(1-f)/(1-p), div_nonneg (by linarith) h.le,
          (div_le_iff₀ h).mpr (by linarith), ?_⟩
  unfold total
  rw [mul_zero, zero_add, mul_div_cancel₀ _ h.ne']

theorem caso_todos (f : ℝ) (h1 : 1 ≤ f) (h2 : f ≤ 1) :
    total 1 0 0 = 1-f := by unfold total; linarith

-- Luz ya liberada antes del primer registro en dos historias.
def llegadas (e : ℝ → Prop) (T t : ℝ) : Prop := e (t-T)
def cortar (e : ℝ → Prop) (q : ℝ) : ℝ → Prop :=
  fun u => e u ∧ u < q

theorem mismo_archivo (e : ℝ → Prop) (q : ℝ) (h : ∀ u, e u → u < q) :
    llegadas (cortar e q) = llegadas e := by
  funext T t
  apply propext
  exact ⟨fun a => a.1, fun a => ⟨a,h _ a⟩⟩

-- Dos detectores a lados opuestos, con c=1. La fuente está en x=0.
-- Al primer registro en A en tiempo a le corresponde un retorno
-- causal a la fuente no antes de 2a. Un pulso en s intermedio es testigo.
theorem pulso_testigo {a b s : ℝ} (hb : a < b)
    (inicio : a < s) (fin : s < 2*a) :
    a < s+b ∧ s+b < 2*a+b ∧ 0 < (s+b)-a ∧ (s+b)-a < a+b := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem predicciones_opuestas {a b s : ℝ} (inicio : a < s) (fin : s < 2*a)
    (emite : ℝ → Prop) (he : emite s) :
    ¬ llegadas (cortar emite a) b (s+b) ∧
       llegadas (cortar emite (2*a)) b (s+b) := by
  unfold llegadas cortar
  rw [add_sub_cancel_right]
  exact ⟨fun h => (not_lt_of_ge inicio.le) h.2,he,fin⟩

-- Una pareja separada espacialmente admite órdenes inversos según el marco.
-- t'=gamma*(delta_t-v*delta_x). La escala positiva no cambia el signo.
theorem orden_relativo (gamma : ℝ) (h : 0 < gamma) :
    (0:ℝ) < 1/4 ∧ gamma*((1:ℝ)/4 - (1:ℝ)/2 * 1) < 0 := by
  constructor
  · norm_num
  · exact mul_neg_of_pos_of_neg h (by norm_num)

theorem orden_causal {dt dx v gamma : ℝ} (h : 0 < gamma)
    (hdt : 0 < dt) (hdx : 0 ≤ dx) (hc : dx ≤ dt) (hv : v < 1) :
    0 < gamma * (dt - v*dx) := by
  apply mul_pos h
  rcases hdx.eq_or_lt with hx | hx
  · rw [← hx,mul_zero,sub_zero]
    exact hdt
  · linarith [mul_lt_mul_of_pos_right hv hx]
end Vida.Quantum.Clic
end

#print axioms Vida.Quantum.Clic.cota_desaparicion
#print axioms Vida.Quantum.Clic.extincion_total_exige
#print axioms Vida.Quantum.Clic.imposible_con_margen
#print axioms Vida.Quantum.Clic.supervivencia_minima
#print axioms Vida.Quantum.Clic.caso_indistinguible
#print axioms Vida.Quantum.Clic.caso_todos
#print axioms Vida.Quantum.Clic.mismo_archivo
#print axioms Vida.Quantum.Clic.pulso_testigo
#print axioms Vida.Quantum.Clic.predicciones_opuestas
#print axioms Vida.Quantum.Clic.orden_relativo
#print axioms Vida.Quantum.Clic.orden_causal
