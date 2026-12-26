module

public import MapEquation.Candidates

/-! Two different depth obstructions. Counts in a padded tree give a
soft iterated-log bound. A cut profile of order 1/log(size) forces a
geometric mean bound along every leaf-to-root path. -/
@[expose] public noncomputable section
namespace MapEquation.Depth
open Finset Real

/-- Number of leaves and sum of k log k over all internal arities k,
in a tree padded by zero-cost unary arities to exactly h layers. -/
inductive Shape : ℕ → ℝ → ℝ → Prop where
  | leaf : Shape 0 1 0
  | node {h r : ℕ} (hr : 0 < r) (n c : Fin r → ℝ)
      (children : ∀ i, Shape h (n i) (c i)) :
      Shape (h+1) (∑ i, n i) (f r + ∑ i, c i)

def soft (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k+1 => 1 + log (soft x k)

theorem soft_pos {x : ℝ} (hx : 1 ≤ x) (j : ℕ) : 1 ≤ soft x j := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [soft]; linarith [log_nonneg ih]

theorem potential {h : ℕ} {n c : ℝ} (tree : Shape h n c) {x : ℝ} (hx : 1 ≤ x) :
    n * soft x h - x ≤ c := by
  induction tree generalizing x with
  | leaf => simp [soft]
  | @node h r hr n c children ih =>
    let y := 1 + log x
    have hy : 1 ≤ y := by unfold y; linarith [log_nonneg hx]
    have sh (j : ℕ) : soft x (j+1) = soft y j := by
      induction j with
      | zero => rfl
      | succ j hj => rw [soft, hj, ← soft]
    have s := sum_le_sum (s := univ) fun i _ => ih i hy
    rw [sum_sub_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
    have b := tangent (show 0 < x by linarith) (show (0:ℝ) ≤ r by positivity)
    rw [sh]
    unfold price at b
    unfold y at *
    linarith only [s,b]

theorem cycle_lower {h : ℕ} {n c : ℝ} (tree : Shape h n c) (hn : 1 ≤ n) :
    soft n h - 1 ≤ c/n := by
  rw [le_div_iff₀ (by linarith : 0 < n)]
  linarith only [potential tree hn]

/-- Upper induction for grouping f consecutive vertices in each bottom
book. m is the ceiling of n/f and b is the previous soft logarithm. -/
theorem cycle_upper_step {n m b k prev : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hb : 1 ≤ b) (hk : 4 ≤ k) (hk' : b ≤ k) (hu : k+1 ≤ 5*b)
    (fill : m*k ≤ 2*n) (ih : prev ≤ m*(b+12)) :
    prev + (n+m)*log (k+1) ≤ n*(1+log b+12) := by
  have hb' : 0 < b := by linarith
  have hp : 0 < k+1 := by linarith
  have hl := log_le_log hp hu
  rw [log_mul (by norm_num) hb'.ne'] at hl
  have ht : log 5 ≤ 2 := by
    have h := log_le_log (by norm_num : 0 < (5:ℝ)) (show (5:ℝ) ≤ 2*3 by norm_num)
    rw [log_mul (by norm_num) (by norm_num)] at h
    linarith [log_two_lt_d9,log_three_bounds.2]
  have hv : m ≤ n/2 := by nlinarith
  linarith only [ih,fill,hv,hn,mul_le_mul_of_nonneg_left hk' hm.le,
    mul_le_mul_of_nonneg_left (show log (k+1) ≤ 2+log b by linarith) hn.le,
    mul_le_mul_of_nonneg_left (show log (k+1) ≤ k by
      linarith [log_le_sub_one_of_pos hp]) hm.le]

/-- A truncated path, possibly padded by ratios one. The sum of the
logarithms of its size ratios telescopes to L. -/
theorem path_lower {h : ℕ} (hh : 0 < h) (ratio : Fin h → ℝ)
    (pos : ∀ i, 0 < ratio i) {L : ℝ} (tel : ∑ i, log (ratio i) = L) :
    (h:ℝ) * (exp (L/h) - 1) ≤ ∑ i, (ratio i - 1) := by
  let a := exp (L/h)
  have ha : 0 < a := exp_pos _
  have pt (i : Fin h) : a * (log (ratio i) - L/h + 1) ≤ ratio i := by
    have hz := log_le_sub_one_of_pos (div_pos (pos i) ha)
    rw [log_div (pos i).ne' ha.ne',show log a = L/h from log_exp _] at hz
    have ht := mul_le_mul_of_nonneg_left hz ha.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ ha.ne'] at ht
    linarith
  have hs := sum_le_sum (s := univ) fun i _ => pt i
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,tel,sum_const,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)] at hs
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (h:ℝ) * (a-1) ≤ _
  linarith only [hs]

theorem quadratic {z : ℝ} (hz : 0 ≤ z) : z^2 / 4 ≤ exp z - 1 := by
  have hb := add_one_le_exp (z/2)
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ z/2+1) hb 2
  rw [sq (exp _),← exp_add,add_halves] at h
  nlinarith

/-- If exponential loss is bounded by a constant multiple of the
logarithmic range L, the number of levels is at least linear in L. -/
theorem depth_necessary {h L C : ℝ} (hh : 0 < h) (hl : 0 < L)
    (hcost : h * (exp (L/h)-1) ≤ C * L) : L ≤ 4*C*h := by
  have hb := (mul_le_mul_of_nonneg_left (quadratic (div_pos hl hh).le) hh.le).trans hcost
  field_simp at hb
  nlinarith

end MapEquation.Depth
