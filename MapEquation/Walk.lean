import MapEquation.CubeProfile

/-! A finite reversible chain with uniform stationary measure. When peeling
a cubic graph, stay put on missing ports and then add half laziness. -/
noncomputable section
namespace MapEquation.Walk
open Finset Real
open scoped Classical

structure Chain (V : Type) [Fintype V] where
  a : V → V → ℝ
  pos : ∀ i j, 0 ≤ a i j
  sym : ∀ i j, a i j = a j i
  row : ∀ i, ∑ j, a i j = 1

variable {V : Type} [Fintype V]

def energy (f : V → ℝ) := ∑ i, f i ^ 2
def dot (f g : V → ℝ) := ∑ i, f i * g i
def mark (s : Finset V) (i : V) : ℝ := if i ∈ s then 1 else 0
def point (x i : V) : ℝ := if i = x then 1 else 0

variable (G : Chain V)
def step (f : V → ℝ) (i : V) := ∑ j, G.a i j * f j
def lazyStep (f : V → ℝ) (i : V) := (f i + step G f i)/2
def grad (f : V → ℝ) := ∑ i, ∑ j, G.a i j * (f i - f j)^2
def variation (f : V → ℝ) := ∑ i, ∑ j, G.a i j * |f i - f j|
def boundary (s : Finset V) := ∑ i ∈ s, ∑ j, G.a i j * (1 - mark s j)

theorem col (i : V) : ∑ j, G.a j i = 1 := by
  simp_rw [G.sym _ i]
  exact G.row _

theorem marginal (f : V → ℝ) : ∑ i, ∑ j, G.a i j * f j = ∑ j, f j := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← sum_mul,col,one_mul]

theorem marginal' (f : V → ℝ) : ∑ i, ∑ j, G.a i j * f i = ∑ i, f i := by
  exact sum_congr rfl fun i _ => by rw [← sum_mul,G.row,one_mul]

theorem contraction (f : V → ℝ) : energy (step G f) ≤ energy f := by
  unfold energy
  rw [← marginal G (fun i => f i ^ 2)]
  refine sum_le_sum fun i _ => ?_
  have h := sum_nonneg (s := univ) fun j _ =>
    mul_nonneg (G.pos i j) (sq_nonneg (f j - step G f i))
  have e : (∑ j, G.a i j * (f j - step G f i)^2) =
      (∑ j, G.a i j * (f j)^2) - 2 * step G f i * step G f i +
        (∑ j, G.a i j) * (step G f i)^2 := by
    conv_rhs => arg 1; arg 2; arg 2; unfold step
    rw [sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e,G.row] at h
  linarith

theorem gradient_identity (f : V → ℝ) :
    grad G f = 2*energy f - 2*dot f (step G f) := by
  have h : grad G f = (∑ i, ∑ j, G.a i j * f i^2) +
      (∑ i, ∑ j, G.a i j * f j^2) - 2*dot f (step G f) := by
    unfold grad dot step
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h,marginal' G (fun i => f i^2),marginal G (fun i => f i^2)]
  unfold energy
  ring

theorem decay (f : V → ℝ) :
    grad G f ≤ 4*(energy f - energy (lazyStep G f)) := by
  have h : 4*energy (lazyStep G f) = energy f + 2*dot f (step G f) + energy (step G f) := by
    unfold energy dot lazyStep
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [gradient_identity]
  linarith only [h,contraction G f]

theorem dot_sym (f g : V → ℝ) : dot f g = dot g f :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem adjoint (f g : V → ℝ) : dot f (lazyStep G g) = dot (lazyStep G f) g := by
  have sym : dot f (step G g) = dot g (step G f) := by
    unfold dot step
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [G.sym]; ring
  have h (u v : V → ℝ) : dot u (lazyStep G v) = (1/2)*(dot u v + dot u (step G v)) := by
    unfold dot lazyStep
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [dot_sym (lazyStep _ _),h,h,sym,dot_sym f g]

theorem power_adjoint (n : ℕ) (f g : V → ℝ) :
    dot f ((lazyStep G)^[n] g) = dot ((lazyStep G)^[n] f) g := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',adjoint,ih,← Function.iterate_succ_apply]

theorem dot_mark (s : Finset V) (f : V → ℝ) : dot (mark s) f = ∑ i ∈ s, f i := by
  simp [dot,mark]

theorem mark_energy (s : Finset V) : energy (mark s) = s.card := by
  simp [energy,mark]

theorem mark_one (s : Finset V) :
    dot (mark s) (lazyStep G (mark s)) = s.card - boundary G s / 2 := by
  rw [dot_mark]
  have h : (s.card:ℝ) = ∑ _i ∈ s, (1:ℝ) := by simp
  rw [h,boundary,div_eq_inv_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [lazyStep,step,mark,if_pos hi,mul_sub,mul_one,sum_sub_distrib,G.row]
  ring

theorem cs (f g : V → ℝ) : dot f g ^ 2 ≤ energy f * energy g :=
  sum_mul_sq_le_sq_mul_sq univ f g

/-- Repeated squaring controls the return mass of a dyadic power. -/
theorem dyadic (s : Finset V) (hs : s.Nonempty) {p : ℝ}
    (hp : p ≤ 1) (small : boundary G s ≤ p*s.card) (j : ℕ) :
    (s.card:ℝ) * (1-p/2)^(2^j:ℕ) ≤ dot (mark s) ((lazyStep G)^[2^j] (mark s)) := by
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  induction j with
  | zero =>
    simp only [pow_zero,pow_one,Function.iterate_one,mark_one]
    linarith
  | succ j ih =>
    let g := (lazyStep G)^[2^j] (mark s)
    have h := cs (mark s) g
    rw [mark_energy] at h
    have b := pow_le_pow_left₀ (show 0 ≤ (s.card:ℝ)*(1-p/2)^(2^j:ℕ)
      by have : 0 ≤ 1-p/2 := by linarith
         positivity) ih 2
    rw [pow_succ, mul_two, Function.iterate_add_apply,power_adjoint,pow_add]
    change _ ≤ dot g g
    have hd : dot g g = energy g := by simp [dot,energy,sq]
    rw [hd]
    apply le_of_mul_le_mul_left _ hc
    change ((s.card:ℝ)*(1-p/2)^(2^j:ℕ))^2 ≤ dot (mark s) g ^2 at b
    linarith only [h,b]

end MapEquation.Walk
