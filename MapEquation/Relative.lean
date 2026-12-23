import MapEquation.Rounding

/-! The relative gap for the ordinary (uncentred) two-level code length.
The graph implementation supplies the error bound on savings. -/
noncomputable section
namespace MapEquation.Grid
open Real Finset
set_option linter.unusedSectionVars false
variable {S : Type*} [Fintype S]

def retained (μ r : S → ℝ) := ∑ s, μ s * (1 - r s) * (-log (μ s))
def length (H : ℝ) (μ r : S → ℝ) := expanded univ H μ (fun s => μ s * r s)

structure Rates (μ r : S → ℝ) : Prop where
  pos : ∀ s, 0 < μ s
  total : ∑ s, μ s = 1
  unit : ∀ s, 0 ≤ r s ∧ r s ≤ 1

theorem small_term {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : h t ≤ 4 := by
  have hlo := tangent zero_lt_one h0
  simp only [price, log_one, zero_add] at hlo
  have hi := Real.log_le_sub_one_of_pos (show 0 < 1+t by linarith)
  unfold h
  have huv : f (1+t) ≤ 2 := by
    unfold f
    nlinarith
  linarith

theorem code_bounds (H : ℝ) {μ r : S → ℝ} (hr : Rates μ r) :
    H - retained μ r - 1 ≤ length H μ r ∧ length H μ r ≤ H - retained μ r + 4 := by
  let q := ∑ s, μ s * r s
  have hq : 0 ≤ q := sum_nonneg fun s _ => mul_nonneg (hr.pos s).le (hr.unit s).1
  have hu : q ≤ 1 := (sum_le_sum fun s _ => mul_le_of_le_one_right
      (hr.pos s).le (hr.unit s).2).trans hr.total.le
  have low := tangent zero_lt_one hq
  simp only [price, log_one, zero_add] at low
  have high : f q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq (log_nonpos hq hu)
  have hl : 0 ≤ ∑ s, μ s * h (r s) := sum_nonneg fun s _ =>
    mul_nonneg (hr.pos s).le (h_nonneg (hr.unit s).1 (hr.unit s).2)
  have hh : (∑ s, μ s * h (r s)) ≤ 4 := by
    have hz := sum_le_sum (s := univ) fun s _ =>
      mul_le_mul_of_nonneg_left (small_term (hr.unit s).1 (hr.unit s).2) (hr.pos s).le
    rwa [← sum_mul, hr.total, one_mul] at hz
  have he : length H μ r = H - retained μ r + f q + ∑ s, μ s * h (r s) := by
    unfold length expanded retained
    simp_rw [expand_local, localTerm, mul_add, ← mul_assoc]
    rw [sum_add_distrib]
    simp only [mul_neg, sum_neg_distrib]
    dsimp [q]
    ring
  constructor <;> linarith

variable {V E X D : Type*} [Fintype V] [Fintype E] [Nonempty E]
  [Fintype X] [Nonempty X] [Fintype D] [Nonempty D] [DecidableEq S]

def coeff (x : ℝ) := (7-x)/8

/-- Uniform soundness for all partitions. The variable err is in nats. -/
theorem no_bound (edges : E → Edge V) {M H n err : ℝ} {μ r : S → ℝ}
    {L R : V → Board X D S}
    (hM : 1 ≤ M) (hH : H = 2 * log (size X) + log M)
    (hr : Rates μ r) (hl : ∀ v, Fits M μ (L v)) (hk : ∀ v, Fits M μ (R v))
    (mix : retained μ r ≤ saving edges μ L R + err)
    (hno : ∀ p, integral p → score2 edges p ≤ n) (hn : 0 ≤ n) :
    coeff n * H - (log M + err + 6) ≤ length H μ r := by
  obtain ⟨p, hp, hs⟩ := sound edges hr.pos hM hl hk
  have h := mul_le_mul_of_nonneg_left (hno p hp) (log_size X)
  have he := (code_bounds H hr).1
  have h0 := log_nonneg hM
  unfold coeff
  rw [hH] at he ⊢
  linarith only [mix, he, h, hs, h0, mul_nonneg hn h0]

theorem yes_bound [DecidableEq X] (edges : E → Edge V) {M H y err : ℝ}
    {r : X → ℝ} (hM : 1 ≤ M) (hH : H = 2 * log (size X) + log M)
    (hr : Rates (uniform X) r) (p : V → ℝ) (hp : integral p)
    (mix : saving edges (uniform X) (fun v => readAxis D (p v)) (fun v => readAxis D (p v))
      ≤ retained (uniform X) r + err)
    (hyes : y ≤ score2 edges p) (hy : y ≤ 1) :
    length H (uniform X) r ≤ coeff y * H + (log M + err + 4) := by
  have hs := complete (X := X) (D := D) edges p hp
  have h := mul_le_mul_of_nonneg_left hyes (log_size X)
  have he := (code_bounds H hr).2
  have h0 := log_nonneg hM
  unfold coeff
  rw [hH] at he ⊢
  linarith only [mix, he, h, hs, h0, mul_le_mul_of_nonneg_right hy h0]

/-- Joint budget for the source slack, cloud overhead, mixing and bounded
code terms. Any fixed strict factor leaves a positive budget. -/
theorem transfer {a y n H δ Y N : ℝ} (ha : 0 ≤ a)
    (hy : Y ≤ (coeff y + δ)*H) (hn : (coeff n - δ)*H ≤ N)
    (hH : 0 < H) (gap : (1+a)*δ < coeff n - a*coeff y) : a*Y < N := by
  have hh := mul_lt_mul_of_pos_right gap hH
  linarith only [hh, hn, mul_le_mul_of_nonneg_left hy ha]

theorem hastad_margin {a : ℝ} (ha : a < 101/100) :
    0 < coeff (11/16) - a * coeff (3/4) := by unfold coeff; linarith

theorem maxcut_margin {a t b : ℝ} (ha : a*(13-t) < 13-b) :
    0 < coeff ((1+b)/2) - a*coeff ((1+t)/2) := by unfold coeff; linarith

theorem additive {y n H δ Y N : ℝ} (hy : Y ≤ (coeff y + δ)*H)
    (hn : (coeff n - δ)*H ≤ N) : ((y-n)/8 - 2*δ)*H ≤ N-Y := by
  unfold coeff at *
  linarith

end MapEquation.Grid
