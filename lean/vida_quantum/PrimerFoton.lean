import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Registro local, selección de resultados y retardo.
La identidad algebraica vale para cualquier matriz compleja finita.
Para interpretar probabilidades físicas se necesita un estado de densidad válido.
-/

noncomputable section
open Finset

namespace Vida.Quantum

section Local

variable {A B X Y Z : Type} [Fintype B] [Fintype X] [Fintype Y] [Fintype Z]

-- A es la fuente. B es el sistema que llega al detector.
-- La traza parcial conserva las entradas diagonales de B y las suma.
def reducida (ρ : A → B → A → B → ℂ) (a a' : A) : ℂ :=
  ∑ b, ρ a b a' b

-- x identifica el resultado fino. El operador local cambia B por una salida Y.
-- Cada rama conserva su peso, sin dividir entre su probabilidad.
def rama (ρ : A → B → A → B → ℂ) (K : X → Y → B → ℂ)
    (x : X) (a : A) (y : Y) (a' : A) (y' : Y) : ℂ :=
  ∑ b, ∑ b', (K x y b * star (K x y' b')) * ρ a b a' b'

-- La entrada (b', b) de la suma de K†K debe ser la de la identidad.
def completa [DecidableEq B] (K : X → Y → B → ℂ) : Prop :=
  ∀ b b', (∑ x, ∑ y, K x y b * star (K x y b')) = if b = b' then 1 else 0

-- El detector puede guardar el registro incluso cuando nadie lo consulta.
def sinSeleccion (ρ : A → B → A → B → ℂ) (K : X → Y → B → ℂ)
    (a a' : A) : ℂ :=
  ∑ x, reducida (rama ρ K x) a a'

-- Reordenamos sumas finitas por pares de índices.
theorem intercambio (f : X → Y → B → B → ℂ) :
    (∑ x, ∑ y, ∑ b, ∑ b', f x y b b') =
      ∑ b, ∑ b', ∑ x, ∑ y, f x y b b' := by
  let g (p : X × Y) (q : B × B) := f p.1 p.2 q.1 q.2
  have h : (∑ p, ∑ q, g p q) = ∑ q, ∑ p, g p q := Finset.sum_comm
  simpa only [Fintype.sum_prod_type, g] using h

-- La suma sobre todos los resultados deja intacta la matriz remota completa.
theorem no_senalizacion [DecidableEq B] (ρ : A → B → A → B → ℂ)
    (K : X → Y → B → ℂ) (hK : completa K) :
    sinSeleccion ρ K = reducida ρ := by
  funext a a'
  unfold sinSeleccion reducida rama
  unfold completa at hK
  rw [intercambio]
  simp only [← Finset.sum_mul]
  simp_rw [hK]
  simp [ite_mul]

-- Para un efecto físico E y un estado válido σ, esta es la regla de Born.
def lectura [Fintype A] (E σ : A → A → ℂ) : ℝ :=
  (∑ a, ∑ a', E a' a * σ a a').re

-- El mismo efecto en A da la misma lectura bajo dos elecciones locales distintas.
theorem lectura_invariante {W : Type} [Fintype W] [Fintype A] [DecidableEq B]
    (ρ : A → B → A → B → ℂ) (K : X → Y → B → ℂ) (L : W → Z → B → ℂ)
    (hK : completa K) (hL : completa L) (E : A → A → ℂ) :
    lectura E (sinSeleccion ρ K) = lectura E (sinSeleccion ρ L) := by
  rw [no_senalizacion ρ K hK, no_senalizacion ρ L hL]

-- Se puede detener el experimento cuando llega el primer clic.
-- Si no llega en la primera ventana, se mide de nuevo la salida Y.
-- Se conservan todas las historias, incluida la ausencia de clic.
theorem parar_al_primer_clic [DecidableEq B] [DecidableEq Y]
    (ρ : A → B → A → B → ℂ) (K : Bool → Y → B → ℂ)
    (L : Bool → Z → Y → ℂ) (hK : completa K) (hL : completa L) (a a' : A) :
    reducida (rama ρ K true) a a' +
      sinSeleccion (rama ρ K false) L a a' = reducida ρ a a' := by
  rw [no_senalizacion _ _ hL]
  have h := congrFun (congrFun (no_senalizacion ρ K hK) a) a'
  simpa only [sinSeleccion, Fintype.sum_bool] using h

-- Una lista permite variar el aparato en cada ventana de tiempo.
-- Si la lista se acaba sin detección, también se cuenta esa rama.
def hastaPrimerClic :
    List (Bool → B → B → ℂ) → (A → B → A → B → ℂ) → A → A → ℂ
  | [], ρ => reducida ρ
  | K :: resto, ρ => fun a a' =>
      reducida (rama ρ K true) a a' + hastaPrimerClic resto (rama ρ K false) a a'

theorem parada_finita [DecidableEq B] (ks : List (Bool → B → B → ℂ))
    (h : ∀ K ∈ ks, completa K) (ρ : A → B → A → B → ℂ) :
    hastaPrimerClic ks ρ = reducida ρ := by
  induction ks generalizing ρ with
  | nil => rfl
  | cons K resto ih =>
    have hK : completa K := h K (by simp)
    have hr : ∀ L ∈ resto, completa L := fun L hL => h L (List.mem_cons_of_mem K hL)
    funext a a'
    simp only [hastaPrimerClic, ih hr]
    have hpaso := congrFun (congrFun (no_senalizacion ρ K hK) a) a'
    simpa only [sinSeleccion, Fintype.sum_bool] using hpaso

end Local

section Ejemplo

-- Una excitación compartida, (|01⟩ + |10⟩) / √2. true significa ocupado.
def bell (a b a' b' : Bool) : ℂ :=
  if a ≠ b ∧ a' ≠ b' then 1 / 2 else 0

-- Factorización como producto exterior dividido por 2 y traza total uno.
def amplitud (a b : Bool) : ℂ := if a ≠ b then 1 else 0

theorem bell_factorizada (a b a' b' : Bool) :
    bell a b a' b' = amplitud a b * star (amplitud a' b') / 2 := by
  by_cases hab : a = b <;> by_cases hab' : a' = b' <;> simp [amplitud, bell, hab, hab']

theorem bell_normalizada : (∑ a, reducida bell a a) = 1 := by
  norm_num [reducida, bell, Fintype.sum_bool]

-- El detector ideal registra x = b y deja el modo de salida y en el vacío.
def detector (x y b : Bool) : ℂ := if x = b ∧ y = false then 1 else 0

theorem detector_completo : completa detector := by
  intro b b'
  cases b <;> cases b' <;> simp [detector]

theorem salida_vacia {A : Type} (ρ : A → Bool → A → Bool → ℂ)
    (x : Bool) (a a' : A) (y y' : Bool) (h : y = true ∨ y' = true) :
    rama ρ detector x a y a' y' = 0 := by
  rcases h with rfl | rfl <;> simp [rama, detector]

-- La diagonal real de una rama da la probabilidad conjunta de a y x.
def conjunta (a x : Bool) : ℝ := (reducida (rama bell detector x) a a).re

theorem tabla_bell (a x : Bool) : conjunta a x = if a = x then 0 else 1 / 2 := by
  cases a <;> cases x <;>
    norm_num [conjunta, reducida, rama, bell, detector, Fintype.sum_bool]

-- El denominador de cada probabilidad condicional es estrictamente positivo.
theorem condicionamiento :
    (∑ x, conjunta false x) = 1 / 2 ∧
    (∑ a, conjunta a true) = 1 / 2 ∧
    (∑ a, conjunta a false) = 1 / 2 ∧
    conjunta false true / (∑ a, conjunta a true) = 1 ∧
    conjunta false false / (∑ a, conjunta a false) = 0 := by
  norm_num [Fintype.sum_bool, tabla_bell]

end Ejemplo

section Interferencia

variable {M : Type} [Fintype M]

-- Dos caminos de igual peso y dos puertos de signo +1 o -1.
-- Las marcas u y v son vectores reales. Se ignora el índice de la marca.
def intensidad (u v : M → ℝ) (s : ℝ) : ℝ :=
  ∑ m, ((u m + s * v m) / 2) ^ 2

theorem intensidad_marcada (u v : M → ℝ) (s : ℝ)
    (hu : ∑ m, u m ^ 2 = 1) (hv : ∑ m, v m ^ 2 = 1) (hs : s ^ 2 = 1) :
    intensidad u v s = (1 + s * ∑ m, u m * v m) / 2 := by
  unfold intensidad
  calc
    _ = ∑ m, (u m ^ 2 / 4 + v m ^ 2 / 4 + s / 2 * (u m * v m)) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [show ((u m + s * v m) / 2) ^ 2 =
        u m ^ 2 / 4 + s ^ 2 * v m ^ 2 / 4 + s / 2 * (u m * v m) from by ring, hs]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul,
        ← Finset.mul_sum, hu, hv]
      ring

theorem marcas_distinguibles (u v : M → ℝ)
    (hu : ∑ m, u m ^ 2 = 1) (hv : ∑ m, v m ^ 2 = 1)
    (hperp : ∑ m, u m * v m = 0) :
    intensidad u u 1 = 1 ∧ intensidad u u (-1) = 0 ∧
    intensidad u v 1 = 1 / 2 ∧ intensidad u v (-1) = 1 / 2 := by
  have huu : ∑ m, u m * u m = 1 := by simpa only [sq] using hu
  rw [intensidad_marcada u u 1 hu hu (by norm_num),
    intensidad_marcada u u (-1) hu hu (by norm_num),
    intensidad_marcada u v 1 hu hv (by norm_num),
    intensidad_marcada u v (-1) hu hv (by norm_num), huu, hperp]
  norm_num

end Interferencia

section Causal

-- Fuente y detector fijos, mismo sistema inercial, D > 0 y c > 0.
-- Una respuesta atribuible al clic debe viajar del detector a la fuente y volver.
theorem demora_minima {D c registro cambio respuesta : ℝ}
    (hD : 0 < D) (hc : 0 < c)
    (ida : D ≤ c * (cambio - registro))
    (vuelta : D ≤ c * (respuesta - cambio)) :
    2 * D / c ≤ respuesta - registro ∧ registro < respuesta := by
  have h : 2 * D / c ≤ respuesta - registro := by
    apply (div_le_iff₀ hc).2
    linarith
  exact ⟨h, sub_pos.mp (lt_of_lt_of_le (div_pos (by linarith) hc) h)⟩

-- Si hubo una emisión en este intervalo, la señal llega tras el registro
-- y antes de la primera respuesta posible. Se supone propagación libre.
theorem luz_en_vuelo {D c registro emision llegada : ℝ}
    (inicio : registro - D / c < emision) (fin : emision < registro + D / c)
    (trayecto : llegada = emision + D / c) :
    registro < llegada ∧ llegada < registro + 2 * D / c := by
  rw [mul_div_assoc]
  constructor <;> linarith

end Causal

#print axioms intercambio
#print axioms no_senalizacion
#print axioms lectura_invariante
#print axioms parar_al_primer_clic
#print axioms parada_finita
#print axioms bell_factorizada
#print axioms bell_normalizada
#print axioms detector_completo
#print axioms salida_vacia
#print axioms tabla_bell
#print axioms condicionamiento
#print axioms intensidad_marcada
#print axioms marcas_distinguibles
#print axioms demora_minima
#print axioms luz_en_vuelo

end Vida.Quantum
