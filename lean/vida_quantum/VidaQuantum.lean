import PrimerFoton
import LimiteClic
import RegionBlanca

/-!
Entrada pública de VIDA Quantum para Lean 4.
Un estado cuántico y los tiempos de un modelo astrofísico son hipótesis
diferentes. Solo se conectan cuando se suministra un modelo de medida.
-/
noncomputable section
namespace Vida.Quantum
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

/-- Probabilidad no seleccionada de que la fuente supere una prueba de supervivencia.
Se requiere, en una aplicación física, modelar E como efecto y ρ como estado. -/
def sobrevive (E : A → A → ℂ) (ρ : A → B → A → B → ℂ) : ℝ :=
  lectura E (reducida ρ)

/-- Tras cualquier protocolo finito local que se detiene en el primer clic,
el resultado de supervivencia sin filtrar las historias es el previo. -/
theorem misma_supervivencia
    (E : A → A → ℂ) (ρ : A → B → A → B → ℂ)
    (ks : List (Bool → B → B → ℂ)) (hc : ∀ K ∈ ks, completa K) :
    lectura E (hastaPrimerClic ks ρ) = sobrevive E ρ := by
  rw [parada_finita ks hc]
  rfl

/-- Si se identifican correctamente los pesos de las ramas y se puede
definir la supervivencia en la fuente, el peso de clics con extinción
no excede la probabilidad total de extinción de referencia. -/
theorem limite_primer_foton
    (E : A → A → ℂ) (ρ : A → B → A → B → ℂ)
    (ks : List (Bool → B → B → ℂ)) (hc : ∀ K ∈ ks, completa K)
    (p s1 s0 : ℝ) (hp : p ≤ 1) (hs : s0 ≤ 1)
    (hdatos : lectura E (hastaPrimerClic ks ρ) = Clic.total p s1 s0) :
    p * (1-s1) ≤ 1 - sobrevive E ρ := by
  have h := misma_supervivencia E ρ ks hc
  have hb : 1 - (1-sobrevive E ρ) - 0 ≤ Clic.total p s1 s0 := by linarith
  simpa using Clic.cota_desaparicion hp hs hb

/-- Si el estado sobreviviría con certeza y algún ensayo da clic, una
operación local de la clase previa no puede destruir ese estado remoto. -/
theorem si_sobrevive_con_certeza
    (E : A → A → ℂ) (ρ : A → B → A → B → ℂ)
    (ks : List (Bool → B → B → ℂ)) (hc : ∀ K ∈ ks, completa K)
    (p s1 s0 : ℝ) (hp : p ≤ 1) (hpos : 0 < p)
    (hs : s0 ≤ 1) (hsi : s1 ≤ 1) (hv : sobrevive E ρ = 1)
    (hdatos : lectura E (hastaPrimerClic ks ρ) = Clic.total p s1 s0) :
    s1 = 1 := by
  have h := limite_primer_foton E ρ ks hc p s1 s0 hp hs hdatos
  apply le_antisymm hsi
  by_contra hno
  have h1 := mul_pos hpos (sub_pos.mpr (lt_of_not_ge hno))
  linarith

/-- Ejemplo numérico de un umbral de refutación. -/
theorem ejemplo_80_05 {s0 : ℝ} (hs : s0 ≤ 1) :
    ¬ (1 - (5:ℝ)/100 - 0 ≤ Clic.total (80/100) 0 s0) := by
  intro h
  have q := Clic.extincion_total_exige (by norm_num : (80:ℝ)/100 ≤ 1) hs h
  norm_num at q
end Vida.Quantum
end

#print axioms Vida.Quantum.misma_supervivencia
#print axioms Vida.Quantum.limite_primer_foton
#print axioms Vida.Quantum.si_sobrevive_con_certeza
#print axioms Vida.Quantum.ejemplo_80_05
