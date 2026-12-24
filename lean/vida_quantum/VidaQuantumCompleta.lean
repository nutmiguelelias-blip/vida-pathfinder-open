import VidaQuantum
import Retorno

/-!
Resultados que vinculan una decisión observacional con las hipótesis.
No se postula una interacción de la medición con la métrica.
-/
noncomputable section
namespace Vida.Quantum

/-- En la geometría de Vaidya saliente del módulo Blanca, un detector
exterior no puede enviar un aviso causal a otra esfera con ambos signos
positivos. No se usa aquí una aproximación de espacio plano. -/
theorem clic_exterior_no_llega {r m : ℝ → ℝ} {a b : ℝ}
    (detector : 2*m a ≤ r a) (hr : 0 < r b)
    (blanca : 0 < Blanca.exterior (r b) ∧ 0 < Blanca.interiorLuz (m b) (r b)) :
    ¬ Blanca.tramo r m a b := by
  intro t
  exact not_lt_of_ge (Blanca.no_entra t detector)
    ((Blanca.dos_expansiones (m b) (r b) hr).mp blanca)

/-- Si se termina la emisión antes del primer registro, ni siquiera
un juez que recibe todas las demoras y todos los tiempos de llegada
puede distinguir las dos leyes a partir de ese archivo. -/
theorem sin_juez_del_archivo (e : ℝ → Prop) (q : ℝ) (h : ∀ u, e u → u < q) :
    ¬ ∃ clasifica : (ℝ → ℝ → Prop) → Bool,
      clasifica (Clic.llegadas (Clic.cortar e q)) = true ∧
      clasifica (Clic.llegadas e) = false :=
  Par.sin_clasificador (Clic.mismo_archivo e q h)

/-- El ruido se descuenta como una cota superior, sin asumir que
los falsos clics sean independientes de la fuente. Se tolera una
cota de desviación marginal y un error en la supervivencia de referencia. -/
theorem prueba_con_fondo {p observado ruido s0 f fmedida sesgo error : ℝ}
    (hp : p ≤ 1) (hs : s0 ≤ 1) (hruido : observado ≤ p + ruido)
    (hsesgo : f ≤ fmedida + sesgo)
    (hsep : fmedida + sesgo + error + ruido < observado) :
    ¬ (1 - f - error ≤ Clic.total p 0 s0) := by
  exact Clic.imposible_con_margen (pMin := observado-ruido) hp hs
    (by linarith) hsesgo (by linarith)

/-- Forma utilizable sin dividir entre una probabilidad pequeña.
Los ensayos con señal y evidencia de supervivencia simultánea tienen
un peso mínimo. -/
theorem peso_minimo_superviviente {p s1 s0 f e : ℝ}
    (hp : p ≤ 1) (hs : s0 ≤ 1) (h : 1 - f - e ≤ Clic.total p s1 s0) :
    p - f - e ≤ p*s1 := by
  linarith [Clic.cota_desaparicion hp hs h]
end Vida.Quantum
end

#print axioms Vida.Quantum.clic_exterior_no_llega
#print axioms Vida.Quantum.sin_juez_del_archivo
#print axioms Vida.Quantum.prueba_con_fondo
#print axioms Vida.Quantum.peso_minimo_superviviente
