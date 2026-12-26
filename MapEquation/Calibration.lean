module

public import MapEquation.Reduction

@[expose] public noncomputable section
namespace MapEquation
open Real

/-- A purely rational interval, using k = floor(log₂ n), suffices.
No call to an exact logarithm is needed in the graph construction. -/
theorem calibrate {n a : ℝ} {k : ℕ} (hk : 10000000 ≤ k)
    (hl : (2:ℝ)^k ≤ n) (hu : n < (2:ℝ)^(k+1))
    (ha : 0.533176 * k ≤ a) (hb : a ≤ 0.53318 * k) :
    Tune a (target a n) := by
  have hkp : (10000000:ℝ) ≤ k := by exact_mod_cast hk
  have hbig : 2000000 ≤ a := by linarith
  have hpos : 0 < a := by linarith
  have hn := lt_of_lt_of_le (by positivity : (0:ℝ) < 2^k) hl
  have hn₁ := log_le_log (by positivity : (0:ℝ) < 2^k) hl
  have hn₂ := log_lt_log hn hu
  rw [log_pow] at hn₁ hn₂
  rw [Nat.cast_add, Nat.cast_one] at hn₂
  have hlo : 1.30002 * a ≤ log n := by
    linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)]
  have hhi : log n ≤ 1.30004 * a := by
    linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le (show 0 ≤ (k:ℝ)+1 by linarith)]
  have hlog : log a ≤ 12 + a / 131072 := by
    have h₁ := log_le_sub_one_of_pos (show 0 < a / (2:ℝ)^17 by positivity)
    rw [log_div hpos.ne' (by norm_num), log_pow] at h₁
    norm_num at h₁
    linarith [log_two_lt_d9]
  have hq : 0 < target a n := by unfold target; positivity
  refine ⟨hbig, hq, ?_, ?_⟩
  · have h₁ : 1/a ≤ 5/(3*a) := by field_simp; norm_num
    have h₂ := log_le_log (by positivity : 0 < 1/a) h₁
    rw [one_div, log_inv] at h₂
    unfold price target
    rw [log_mul hn.ne' (by positivity)]
    linarith
  · have h₁ : target a n ≤ n := by
      apply mul_le_of_le_one_right hn.le
      rw [div_le_one (by positivity : 0 < 3*a)]
      linarith
    unfold price
    linarith [log_le_log hq h₁]

theorem refCost_bound (U J : Type) [Fintype U] [Fintype J] [Nonempty U] [Nonempty J]
    {a : ℝ} (t : Tune a (target a (Grid.size U))) :
    refCost U J a ≤ log (Fintype.card J) + 3.2654 := by
  have hn : 0 < Grid.size U := by unfold Grid.size; exact_mod_cast Fintype.card_pos
  have hj : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  unfold refCost
  rw [log_mul hn.ne' hj.ne', add_sub_cancel_left, add_le_add_iff_left, div_le_iff₀ hn]
  unfold benchmark
  linarith [mul_le_mul_of_nonneg_left (ideal_upper t) hn.le, t.pos]

/-- If the source packing leaves ε of the vertices uncovered, adding
15 vertices per edge dilutes the uncovered fraction by at most 47/2. -/
theorem dilution {v e p ε : ℝ} (he : 2 * e ≤ 3 * v)
    (hε : 0 ≤ ε) (hp : 3 * p ≤ (1 - ε) * v) :
    3 * (p + 5 * e) ≤ (1 - 2 * ε / 47) * (v + 15 * e) := by
  linarith [mul_le_mul_of_nonneg_left he hε]

end MapEquation
