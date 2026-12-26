module

public import MapEquation.Approximation

/-! Finite radius averaging and deterministic conditional expectation.
Rows are intervals between successive distances. Their normalized widths
are the probabilities used by the analysis. -/
@[expose] public noncomputable section
namespace MapEquation.MetricRounding
open Finset Real

theorem harmonic (m : ℕ) : ∑ i ∈ range m, 1 / ((i:ℝ)+1) ≤ 1 + log (m:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,Nat.cast_succ]
    by_cases h : m = 0
    · simp [h]
    have hm : 0 < (m:ℝ) := by positivity
    have hp : 0 < (m:ℝ)+1 := by positivity
    have hl := log_le_sub_one_of_pos (div_pos hm hp)
    rw [log_div hm.ne' hp.ne',show (m:ℝ)/((m:ℝ)+1) =
        1 - 1/((m:ℝ)+1) by field_simp; ring] at hl
    linarith

variable {R E C : Type*} [Fintype R] [Fintype E] [Fintype C]

/-- Rank the centers by their nearer distance. Each contributes only on
intervals between its two distances. The cost is for one edge. -/
theorem radius_average (m : ℕ) (p charge : R → ℝ) (active : R → ℕ → ℝ)
    (d : ℝ) (hd : 0 ≤ d) (hp : ∀ r, 0 ≤ p r)
    (rank : ∀ r, charge r ≤ ∑ i ∈ range m, active r i / ((i:ℝ)+1))
    (width : ∀ i < m, ∑ r, p r * active r i ≤ 4*d) :
    ∑ r, p r * charge r ≤ 4*d*(1+log m) := by
  have h := sum_le_sum (s := univ) fun r _ => mul_le_mul_of_nonneg_left (rank r) (hp r)
  apply h.trans
  simp_rw [mul_sum,div_eq_mul_inv,← mul_assoc]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ range m, 4*d * (1/((i:ℝ)+1)) := by
      refine sum_le_sum fun i hi => ?_
      rw [← sum_mul,one_div]
      exact mul_le_mul_of_nonneg_right (width i (mem_range.mp hi)) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic m) (by positivity)

theorem best_radius [Nonempty R] (p : R → ℝ) (charge : R → E → ℝ)
    (b : E → ℝ) (hp : ∀ r, 0 ≤ p r) (one : ∑ r, p r = 1)
    (budget : ∀ e, ∑ r, p r * charge r e ≤ b e) :
    ∃ r, ∑ e, charge r e ≤ ∑ e, b e := by
  obtain ⟨r,_,small⟩ := exists_min_image univ (fun r => ∑ e, charge r e) univ_nonempty
  have h := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (small j (mem_univ _)) (hp j)
  rw [← sum_mul,one,one_mul] at h
  simp_rw [mul_sum] at h
  rw [sum_comm] at h
  exact ⟨r,h.trans (sum_le_sum fun e _ => budget e)⟩

/-- Among the remaining centers one has nonpositive net charge.
Each touched edge spends its entire conditional probability budget. -/
theorem choose_center [Nonempty C] (touch split : C → E → ℝ)
    (prob : E → ℝ) (balance : ∀ e, ∑ c, split c e = (∑ c, touch c e) * prob e) :
    ∃ c, (∑ e, split c e) ≤ ∑ e, touch c e * prob e := by
  have h : ∑ c, ∑ e, split c e ≤ ∑ c, ∑ e, touch c e * prob e := by
    rw [sum_comm, sum_comm (f := fun c e => touch c e * prob e)]
    refine sum_le_sum fun e _ => ?_
    rw [← sum_mul, balance]
  obtain ⟨c,_,hc⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨c,hc⟩

end MapEquation.MetricRounding
