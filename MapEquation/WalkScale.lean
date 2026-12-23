import MapEquation.CubeProfile
import MapEquation.Comparison

noncomputable section
namespace MapEquation.Walk
open Finset Real Transport Grid Hier

/-- Normalized remaining vertex mass r, next mass s and newly cut edge
fraction b. The reference partition cuts at most a p fraction. -/
theorem peel_step {r s b p : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (_small : s ≤ r)
    (cost : b ≤ 14*(r-s)*√(p/r)) :
    b ≤ 28*√p*(√r-√s) := by
  rw [Real.sqrt_div' _ hr.le] at cost
  refine cost.trans ?_
  have hr' := Real.sq_sqrt hr.le
  have hs' := Real.sq_sqrt hs
  rw [← mul_div_assoc,div_le_iff₀ (sqrt_pos_of_pos hr)]
  have h : r-s ≤ 2*(√r-√s)*√r := by nlinarith [sq_nonneg (√r-√s)]
  linarith only [mul_le_mul_of_nonneg_left h (sqrt_nonneg p)]

theorem peel (r b : ℕ → ℝ) (p : ℝ) (m : ℕ) (start : r 0 = 1)
    (step : ∀ i < m, 0 < r i ∧ 0 ≤ r (i+1) ∧ r (i+1) ≤ r i ∧
      b i ≤ 14*(r i-r (i+1))*√(p/r i)) :
    ∑ i ∈ range m, b i ≤ 28*√p := by
  have h := sum_le_sum (s := range m) fun i hi => by
    obtain ⟨a,d,c,e⟩ := step i (mem_range.mp hi)
    exact peel_step a d c e
  rw [← mul_sum,sum_range_sub' (fun i => √(r i)),start,sqrt_one] at h
  nlinarith only [h,mul_nonneg (sqrt_nonneg p) (sqrt_nonneg (r m))]

def total (m : ℕ) (c : ℕ → ℝ) := ∑ i ∈ range m, (2:ℝ)^i*c i

theorem weighted (m : ℕ) (c : ℕ → ℝ) :
    (total m c)^2 ≤ ((2:ℝ)^m-1)*total m (fun i => (c i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (range m) (fun i => √((2:ℝ)^i))
    (fun i => √((2:ℝ)^i)*c i)
  have eq (i : ℕ) : (√((2:ℝ)^i))^2 = (2:ℝ)^i := sq_sqrt (by positivity)
  have geom (j : ℕ) : ∑ i ∈ range j, (2:ℝ)^i = 2^j-1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,ih,pow_succ]; ring
  simp only [← mul_assoc,← sq,mul_pow,eq,geom] at h
  exact h

variable {E I : Type} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]

/-- The observable sum of squared cut rates is a lower certificate for
any reference code with the stated per-scale guarantees. -/
theorem certificate (B : Transport.Certificate E I) (m : ℕ) (c : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ c i)
    (bound : ∀ i < m, c i ≤ 28*√(tailAt (radius B) i)) :
    total m (fun i => (c i)^2) ≤ 84672*av B.cost := by
  have h (i : ℕ) (hi : i < m) : (c i)^2 ≤ 784*tailAt (radius B) i := by
    have ht : 0 ≤ tailAt (radius B) i := Grid.nonneg fun _ => by split <;> norm_num
    have a := pow_le_pow_left₀ (hn i) (bound i hi) 2
    rw [mul_pow,sq_sqrt ht] at a
    linarith
  have b := sum_le_sum (s := range m) fun i hi =>
    mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (by positivity : 0 ≤ (2:ℝ)^i)
  simp_rw [mul_left_comm ((2:ℝ)^_) (784:ℝ)] at b
  rw [← mul_sum] at b
  unfold total
  linarith only [b,integrated_tail (radius B) (radius_nonneg B) m,radius_mean B,
    B.minimum,log_two_gt_d9]

theorem largest (m : ℕ) (cut : ℕ → E → ℝ) (r : E → ℝ) (hn : ∀ i e, 0 ≤ cut i e)
    (last : ∀ e, r e ≤ 7 ∨ ∃ i < m, 1 ≤ cut i e ∧ r e ≤ 2+10*(2:ℝ)^i) :
    av r ≤ 7 + 10*total m (fun i => av (cut i)) := by
  let g (e : E) := total m (fun i => cut i e)
  have h (e : E) : r e ≤ 7 + 10*g e := by
    have hp : ∀ i ∈ range m, 0 ≤ (2:ℝ)^i * cut i e := fun i _ =>
      mul_nonneg (by positivity) (hn i e)
    unfold g total
    rcases last e with a | ⟨i,hi,hc,hr⟩
    · linarith [sum_nonneg hp]
    · linarith [single_le_sum hp (mem_range.mpr hi),
        mul_le_mul_of_nonneg_left hc (show 0 ≤ (2:ℝ)^i by positivity)]
  have b := Grid.mono (g := r) (k := fun e => 7 + 10*g e) h
  rw [av_add,Grid.const,scale] at b
  suffices av g = total m (fun i => av (cut i)) by rwa [← this]
  unfold g total
  simp_rw [← scale]
  unfold av
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

variable {U T P : Type} [Fintype U] [Nonempty U] [DecidableEq U]
  [Fintype P] [Nonempty P] [Fintype T] [DecidableEq T]

def bits (G : Regular U P) (A : Tree U T) (z : U × P) :=
  (log (size U) + log (massOf A (atBook G A z))) / log 2

theorem output (G : Regular U P) (A : Tree U T) (m : ℕ) (cut : ℕ → U × P → ℝ)
    (hn : ∀ i e, 0 ≤ cut i e)
    (last : ∀ e, bits G A e ≤ 7 ∨ ∃ i < m, 1 ≤ cut i e ∧ bits G A e ≤ 2+10*(2:ℝ)^i)
    (exits : ∑ v, exitOf G A v ≤ total m (fun i => av (cut i))) :
    mapCost G A ≤ 1+8*log 2+12*log 2*total m (fun i => av (cut i)) := by
  have h := largest m cut (bits G A) hn last
  have eq : av (bits G A) = (log 2)⁻¹ * structural G A := by
    unfold bits structural
    simp_rw [div_eq_inv_mul]
    rw [scale,av_add,Grid.const]
  rw [eq] at h
  have hp : 0 < log 2 := by linarith [log_two_gt_d9]
  have h' := (inv_mul_le_iff₀ hp).mp h
  linarith only [h',structural_upper G A,mul_le_mul_of_nonneg_left exits hp.le]

theorem sqrt_bound (B : Transport.Certificate E I) (G : Regular U P) (A : Tree U T)
    (m : ℕ) (cut : ℕ → U × P → ℝ) (H : ℝ) (room : (2:ℝ)^m-1 ≤ 2*H)
    (hn : ∀ i e, 0 ≤ cut i e)
    (last : ∀ e, bits G A e ≤ 7 ∨ ∃ i < m, 1 ≤ cut i e ∧ bits G A e ≤ 2+10*(2:ℝ)^i)
    (exits : ∑ v, exitOf G A v ≤ total m (fun i => av (cut i)))
    (bound : ∀ i < m, av (cut i) ≤ 28*√(tailAt (radius B) i)) :
    mapCost G A ≤ 7+3500*√(H*av B.cost) := by
  let c := fun i => av (cut i)
  have h := certificate B m c (fun i => Grid.nonneg (hn i)) bound
  have hp : 0 ≤ (2:ℝ)^m - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hq : 0 ≤ total m (fun i => (c i)^2) := sum_nonneg fun i _ => by positivity
  have b := (weighted m c).trans (mul_le_mul room h hq (hp.trans room))
  have s : total m c ≤ 412*√(H*av B.cost) := by
    have hh : 0 ≤ H := by linarith
    have hl : 0 ≤ av B.cost := by linarith [B.minimum,log_two_gt_d9]
    have hs := sq_sqrt (mul_nonneg hh hl)
    have e : total m c ≤ √((412*√(H*av B.cost))^2) := by
      apply le_sqrt_of_sq_le
      rw [mul_pow,hs]
      linarith only [b,mul_nonneg hh hl]
    rwa [sqrt_sq (by positivity)] at e
  have a := output G A m cut hn last exits
  have l : 0 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [a,log_two_lt_d9,mul_le_mul_of_nonneg_left s l,
    mul_le_mul_of_nonneg_right log_two_lt_d9.le (sqrt_nonneg (H*av B.cost)),sqrt_nonneg (H*av B.cost)]

end MapEquation.Walk
