module

public import MapEquation.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Natural logarithms throughout. The base of the logarithm changes all costs
by one global factor. No floating point constants or numerical oracles are used. -/
@[expose] public noncomputable section
namespace MapEquation
open Real Finset

theorem log_support {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    x * (log a + 1) - a ≤ x * log x := by
  have hu := Real.log_le_sub_one_of_pos (div_pos ha hx)
  rw [log_div ha.ne' hx.ne'] at hu
  have hm := mul_le_mul_of_nonneg_left hu hx.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at hm
  linarith

theorem tangent {q z : ℝ} (hq : 0 < q) (hz : 0 ≤ z) :
    price q * z - q ≤ f z := by
  rcases hz.eq_or_lt with he|he
  · subst z
    simp [f, hq.le]
  · simpa [price, f, mul_comm] using log_support he hq

theorem h_nonneg {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) : 0 ≤ h r := by
  have h1 := log_nonneg (show 1 ≤ 1+r by linarith)
  have h2 := log_nonpos hr hu
  unfold h f
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2)
    (mul_nonpos_of_nonneg_of_nonpos hr h2)).trans (mul_nonneg (by linarith) h1))

theorem log_three_bounds : 1.098612 < log 3 ∧ log 3 < 1.098613 := by
  have h1 := log_le_sub_one_of_pos (show 0 < (3:ℝ)^53 / 2^84 by norm_num)
  have h2 := log_le_sub_one_of_pos (show 0 < (2:ℝ)^84 / 3^53 by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_pow, log_pow] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

theorem log32 : 3.4 < log 32 ∧ log 32 < 4 := by
  rw [show (32:ℝ) = 2^5 by norm_num, log_pow]
  norm_num
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

theorem small_h {r : ℝ} (hr : 0 < r) (hu : r ≤ 1 / 1000000) : h r ≤ 0.000034 := by
  have ha : log ((2:ℝ)^18) < 13 := by
    rw [log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have hs := log_support hr (show 0 < ((2:ℝ)^18)⁻¹ by norm_num)
  rw [log_inv] at hs
  have hl := log_le_sub_one_of_pos (by linarith : 0 < 1+r)
  have hp := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1+r)
  unfold h f
  rw [show ((2:ℝ)^18)⁻¹ = 1 / 262144 by norm_num] at hs
  have h₁ : (1+r) * log (1+r) ≤ 2*r := by
    linarith [mul_le_mul_of_nonneg_left (show r ≤ 1 by linarith) hr.le]
  have h₂ : -12*r - 1 / 262144 ≤ r * log r := by
    apply le_trans _ hs
    rw [mul_comm (-12:ℝ)]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (show (-12:ℝ) ≤ -log ((2:ℝ)^18) + 1 by linarith only [ha]) hr.le) le_rfl
  norm_num at hu ⊢
  linarith only [h₁,h₂,hu]

theorem ideal_upper {a q : ℝ} (t : Tune a q) : ideal a q ≤ 3.2654 := by
  have ha : 0 < a := by linarith [t.big]
  have hp : 0 < 5 / (3*a) := by positivity
  have hu : 5 / (3*a) ≤ 1 / 1000000 := by
    rw [div_le_iff₀ (by positivity : 0 < 3*a)]
    linarith [t.big]
  have hq : price q * (5 / (3*a)) ≤ 1.30005 * (5/3) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 3*a)]
    linarith [t.hi]
  unfold ideal charge localTerm
  linarith [small_h hp hu, log_three_bounds.2,
    mul_nonneg hp.le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))]

/-- Two rational lower bounds, one for large modules, one for the remaining cuts. -/
theorem large {a q x r : ℝ} (t : Tune a q) (hx : 32 ≤ x)
    (hr : 0 ≤ r) (hu : r ≤ 1) : 3.4 ≤ charge q x r := by
  have hl := log_le_log (by norm_num : (0:ℝ) < 32) hx
  have hp : 3.4 ≤ price q := by linarith [t.big, t.lo]
  unfold charge localTerm
  linarith [mul_le_mul_of_nonneg_left (log32.1.le.trans hl) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hp hr, h_nonneg hr hu]

theorem small {a q x b r : ℝ} (t : Tune a q) (hx : 0 < x) (hu : x ≤ 32)
    (hr : 0 ≤ r) (hv : r ≤ 1) (hb : b = a * x * r) :
    x * log x + 1.30 * b ≤ x * charge q x r := by
  have hl := log_le_log hx hu
  have hp : 1.30 * a ≤ price q - log x := by linarith [t.lo, log32.2]
  unfold charge localTerm
  rw [hb]
  linarith [mul_le_mul_of_nonneg_right hp (mul_nonneg hx.le hr),
    mul_nonneg hx.le (h_nonneg hr hv)]

end MapEquation
