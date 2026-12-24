import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tres pulsos de un mismo frente

Se trabaja con segundos reales y una proyección fija por estación. La magnitud
`b` es la posición proyectada hacia la fuente, dividida por la velocidad de la
luz. Los errores son cotas deterministas. Las hipótesis de frente plano,
correspondencia de pulsos y calibración se deben justificar por separado.

Los resultados no asignan una causa física a una ráfaga concreta.
-/

namespace Frente

def llegada (e b η : ℝ) : ℝ := e - b + η

/- La convención de signo es A menos B. El término geométrico es bB menos bA. -/
theorem cancela_emision (e bA bB ηA ηB : ℝ) :
    llegada e bA ηA - llegada e bB ηB = (bB - bA) + (ηA - ηB) := by
  unfold llegada
  ring

theorem cota_demora {e bA bB ηA ηB εA εB : ℝ}
    (ha : |ηA| ≤ εA) (hb : |ηB| ≤ εB) :
    |(llegada e bA ηA - llegada e bB ηB) - (bB - bA)| ≤ εA + εB := by
  rw [cancela_emision, add_sub_cancel_left]
  exact (abs_sub _ _).trans (add_le_add ha hb)

/- En la misma estación, la proyección se mantiene fija entre los dos pulsos. -/
theorem orden_conservado {e₁ e₂ b η₁ η₂ ε₁ ε₂ : ℝ}
    (h₁ : |η₁| ≤ ε₁) (h₂ : |η₂| ≤ ε₂) (h : ε₁ + ε₂ < e₂ - e₁) :
    llegada e₁ b η₁ < llegada e₂ b η₂ := by
  unfold llegada
  linarith only [h, (abs_le.mp h₁).2, (abs_le.mp h₂).1]

/- Cada demora medida d con margen w admite los valores Δ entre d-w y d+w. -/
theorem banda (d w Δ : ℝ) : |d - Δ| ≤ w ↔ d - w ≤ Δ ∧ Δ ≤ d + w := by
  rw [abs_le]
  constructor
  · rintro ⟨h, k⟩
    exact ⟨by linarith only [k], by linarith only [h]⟩
  · rintro ⟨h, k⟩
    exact ⟨by linarith only [k], by linarith only [h]⟩

theorem disjuntas_excluyen_demora {d₁ d₂ w₁ w₂ : ℝ}
    (h : d₁ + w₁ < d₂ - w₂ ∨ d₂ + w₂ < d₁ - w₁) :
    ¬ ∃ Δ : ℝ, |d₁ - Δ| ≤ w₁ ∧ |d₂ - Δ| ≤ w₂ := by
  rintro ⟨Δ, h₁, h₂⟩
  obtain ⟨a, b⟩ := (banda _ _ _).mp h₁
  obtain ⟨c, d⟩ := (banda _ _ _).mp h₂
  cases h with
  | inl h => exact (not_lt_of_ge (c.trans b)) h
  | inr h => exact (not_lt_of_ge (a.trans d)) h

/- El borde compartido cuenta como compatible. Esto solo exige una misma
demora numérica, sin imponer la distancia entre estaciones ni un origen. -/
theorem tres_bandas (d₁ d₂ d₃ w₁ w₂ w₃ : ℝ) :
    (∃ Δ : ℝ, |d₁ - Δ| ≤ w₁ ∧ |d₂ - Δ| ≤ w₂ ∧ |d₃ - Δ| ≤ w₃) ↔
    max (max (d₁ - w₁) (d₂ - w₂)) (d₃ - w₃) ≤
      min (min (d₁ + w₁) (d₂ + w₂)) (d₃ + w₃) := by
  simp only [banda]
  constructor
  · rintro ⟨Δ, ⟨a, b⟩, ⟨c, d⟩, ⟨f, g⟩⟩
    exact (max_le (max_le a c) f).trans (le_min (le_min b d) g)
  · intro h
    let L := max (max (d₁ - w₁) (d₂ - w₂)) (d₃ - w₃)
    have hL : max (max (d₁ - w₁) (d₂ - w₂)) (d₃ - w₃) ≤ L := le_rfl
    rw [max_le_iff, max_le_iff] at hL
    rw [le_min_iff, le_min_iff] at h
    exact ⟨L, ⟨hL.1.1, h.1.1⟩, ⟨hL.1.2, h.1.2⟩, ⟨hL.2, h.2⟩⟩

/- H y S representan cuentas en las bandas dura y blanda, respectivamente. -/
noncomputable def dureza (H S : ℝ) : ℝ := H / (H + S)

theorem aumento_iff {H₁ S₁ H₂ S₂ : ℝ}
    (p : 0 < H₁ + S₁) (q : 0 < H₂ + S₂) :
    dureza H₁ S₁ < dureza H₂ S₂ ↔ H₁ * S₂ < H₂ * S₁ := by
  unfold dureza
  rw [div_lt_div_iff₀ p q, mul_add, mul_add, mul_comm H₂ H₁, add_lt_add_iff_left]

/- Intervalos cerrados estrictamente positivos. El resultado uniforme supone
que todas las combinaciones son admisibles. No necesita un modelo de ruido
aleatorio y tampoco estima la probabilidad de cubrir las cuentas verdaderas. -/
structure Cuenta where
  inf : ℝ
  sup : ℝ
  positiva : 0 < inf
  orden : inf ≤ sup

def dentro (I : Cuenta) (x : ℝ) : Prop := I.inf ≤ x ∧ x ≤ I.sup

theorem aumento_uniforme_iff (A B C D : Cuenta) :
    (∀ H₁ S₁ H₂ S₂ : ℝ, dentro A H₁ → dentro B S₁ → dentro C H₂ → dentro D S₂ →
      dureza H₁ S₁ < dureza H₂ S₂) ↔ A.sup * D.sup < C.inf * B.inf := by
  constructor
  · intro h
    have p := add_pos (A.positiva.trans_le A.orden) B.positiva
    have q := add_pos C.positiva (D.positiva.trans_le D.orden)
    exact (aumento_iff p q).mp
      (h A.sup B.inf C.inf D.sup ⟨A.orden, le_rfl⟩ ⟨le_rfl, B.orden⟩
        ⟨le_rfl, C.orden⟩ ⟨D.orden, le_rfl⟩)
  · intro h H₁ S₁ H₂ S₂ a b c d
    have p := A.positiva.trans_le a.1
    have q := B.positiva.trans_le b.1
    have r := C.positiva.trans_le c.1
    have s := D.positiva.trans_le d.1
    apply (aumento_iff (add_pos p q) (add_pos r s)).mpr
    have u := mul_le_mul a.2 d.2 s.le (p.trans_le a.2).le
    have v := mul_le_mul c.1 b.1 B.positiva.le r.le
    exact (u.trans_lt h).trans_le v

/- Dos direcciones unitarias distintas dan la misma proyección en una base
orientada según el eje x. Las tres emisiones, errores y cuentas de cada
estación se mantienen iguales en las dos alternativas por construcción. -/
structure Direccion where
  x : ℝ
  y : ℝ
  z : ℝ

def unitaria (n : Direccion) : Prop := n.x ^ 2 + n.y ^ 2 + n.z ^ 2 = 1

def registro (n : Direccion) (x : ℝ) (e η H S : Fin 3 → ℝ) (i : Fin 3) :
    ℝ × ℝ × ℝ := (llegada (e i) (x * n.x) (η i), H i, S i)

theorem ambiguedad_de_una_base :
    ∃ n m : Direccion, unitaria n ∧ unitaria m ∧ n ≠ m ∧
      ∀ (x : ℝ) (e η H S : Fin 3 → ℝ), registro n x e η H S = registro m x e η H S := by
  refine ⟨⟨3/5, 4/5, 0⟩, ⟨3/5, -4/5, 0⟩, ?_, ?_, ?_, ?_⟩
  · norm_num [unitaria]
  · norm_num [unitaria]
  · intro h
    have h' := congrArg Direccion.y h
    norm_num at h'
  · intro x e η H S
    rfl

/- Límite lógico condicional. Si dos historias difieren en un hecho interno
pero producen los mismos datos exteriores, ninguna regla sobre esos datos
decide el hecho para todas las historias. No se postula que existan dos
soluciones físicas de una teoría gravitatoria que cumplan estas premisas. -/
theorem limite_de_inferencia {Historia Datos : Type}
    (observar : Historia → Datos) (hecho : Historia → Prop)
    {a b : Historia} (h : observar a = observar b) (ha : hecho a) (hb : ¬ hecho b) :
    ¬ ∃ regla : Datos → Prop, ∀ t, regla (observar t) ↔ hecho t := by
  rintro ⟨regla, correcta⟩
  have dato := (correcta a).mpr ha
  rw [h] at dato
  exact hb ((correcta b).mp dato)

#print axioms cancela_emision
#print axioms cota_demora
#print axioms orden_conservado
#print axioms banda
#print axioms disjuntas_excluyen_demora
#print axioms tres_bandas
#print axioms aumento_iff
#print axioms aumento_uniforme_iff
#print axioms ambiguedad_de_una_base
#print axioms limite_de_inferencia

end Frente
