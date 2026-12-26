module

public import MapEquation.WalkScale
public import MapEquation.WalkSweep

/-! Sufficient progress between scales, with the previous crossing fraction
as the normalizing measure. The recurrence does not follow from degree alone. -/
@[expose] public noncomputable section
namespace MapEquation.Walk
open Finset Real Transport Grid Hier

/-- Rounding one block to a most frequent label changes no more ports than
sampling an independent second port. Entries are unnormalized counts. -/
theorem majority {J : Type} [Fintype J] (w : J → ℝ) (hn : ∀ i, 0 ≤ w i)
    (j : J) (most : ∀ i, w i ≤ w j) :
    (∑ i, w i)*((∑ i, w i)-w j) ≤ ∑ i, w i*((∑ u, w u)-w i) := by
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (most i) _) (hn i)

/-- Transfer the walk guarantee on the port chain back to the input.
q is the old cut rate, c the new one, y the rounded port cut, x the
reference port cut and p the original reference rate. -/
theorem port_step {q c y x p B : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) (_hy : 0 ≤ y)
    (hx : 0 ≤ x) (reference : q*x ≤ max 1 (2*B)*p)
    (walk : y ≤ 28*√x) (lift : c ≤ q*y) :
    c^2 ≤ 784*max 1 (2*B)*p*q := by
  have a := pow_le_pow_left₀ hc (lift.trans (mul_le_mul_of_nonneg_left walk
    (by positivity))) 2
  rw [mul_pow,mul_pow,sq_sqrt hx] at a
  linarith only [a,mul_le_mul_of_nonneg_right reference hq]

/-- Even a one-quarter residual plus a linear comparison is sufficient. -/
theorem linear_progress (m : ℕ) (q p : ℕ → ℝ) (D : ℝ) (start : q 0 = 1)
    (hn : ∀ i, 0 ≤ q i)
    (localStep : ∀ i < m, q (i+1) ≤ q i/4 + D*p i) :
    total m (fun i => q (i+1)) ≤ 1/2 + 2*D*total m p := by
  have prev (j : ℕ) : total j q ≤ 1+2*total j (fun i => q (i+1)) := by
    have eq (n : ℕ) : total (n+1) q = 1+2*total n (fun i => q (i+1)) := by
      unfold total
      rw [sum_range_succ',start,mul_sum]
      simp only [pow_succ,pow_zero,one_mul,mul_right_comm,mul_assoc]
      ring_nf
    have h := eq j
    unfold total at h ⊢
    rw [sum_range_succ] at h
    linarith only [h,mul_nonneg (by positivity : 0 ≤ (2:ℝ)^j) (hn j)]
  have h := sum_le_sum (s := range m) fun i hi =>
    mul_le_mul_of_nonneg_left (localStep i (mem_range.mp hi)) (by positivity : 0 ≤ (2:ℝ)^i)
  simp only [mul_add,mul_div_assoc',mul_left_comm ((2:ℝ)^_) D,sum_add_distrib,← mul_sum] at h
  have b := prev m
  unfold total at b ⊢
  simp only [div_eq_mul_inv,← sum_mul] at h
  linarith only [h,b]

/-- Quadratic progress implies the linear condition, including at zero. -/
theorem progress (m : ℕ) (q p : ℕ → ℝ) (D : ℝ) (start : q 0 = 1)
    (hn : ∀ i, 0 ≤ q i)
    (comp : ∀ i < m, 0 ≤ D*p i)
    (step : ∀ i < m, (q (i+1))^2 ≤ D*p i*q i) :
    total m (fun i => q (i+1)) ≤ 1/2 + 2*D*total m p := by
  have localStep (i : ℕ) (hi : i < m) : q (i+1) ≤ q i/4 + D*p i := by
    rcases (hn i).eq_or_lt with h|h
    · have a := step i hi
      rw [← h,mul_zero] at a
      have hz : q (i+1) = 0 := by nlinarith
      -- We use a nonnegative comparison also when the old cut vanishes.
      rw [hz,← h]
      simpa using comp i hi
    · apply le_of_mul_le_mul_right _ h
      linarith only [step i hi,sq_nonneg (q (i+1)-q i/2)]
  exact linear_progress m q p D start hn localStep

variable {E I : Type} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]

theorem linear_profile (R : Transport.Certificate E I) (m : ℕ)
    (q : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D) (start : q 0 = 1) (hn : ∀ i, 0 ≤ q i)
    (step : ∀ i < m, q (i+1) ≤ q i/4 + D*tailAt (radius R) i) :
    total m (fun i => q (i+1)) ≤ 1/2 + 216*D*av R.cost := by
  have h := linear_progress m q (tailAt (radius R)) D start hn step
  have b : total m (tailAt (radius R)) ≤ 108*av R.cost := by
    unfold total
    linarith only [integrated_tail (radius R) (radius_nonneg R) m,radius_mean R,
      R.minimum,log_two_gt_d9]
  linarith only [h,mul_le_mul_of_nonneg_left b hD]

theorem constant_profile (R : Transport.Certificate E I) (m : ℕ)
    (q : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D) (start : q 0 = 1) (hn : ∀ i, 0 ≤ q i)
    (step : ∀ i < m, (q (i+1))^2 ≤ D*tailAt (radius R) i*q i) :
    total m (fun i => q (i+1)) ≤ 1/2 + 216*D*av R.cost := by
  have h := progress m q (tailAt (radius R)) D start hn (fun i _ => mul_nonneg hD (Grid.nonneg fun _ => by split <;> norm_num)) step
  have b : total m (tailAt (radius R)) ≤ 108*av R.cost := by
    unfold total
    linarith only [integrated_tail (radius R) (radius_nonneg R) m,radius_mean R,
      R.minimum,log_two_gt_d9]
  linarith only [h,mul_le_mul_of_nonneg_left b hD]

/-- A local expansion witness up to t bits already suffices for a
linear floor, even for graphs with tiny balanced cuts. -/
theorem local_floor (R : Transport.Certificate E I) (t : ℝ)
    (small : (1:ℝ)/6 ≤ av (fun e => if t < radius R e then (1:ℝ) else 0)) :
    t ≤ 324*av R.cost := by
  have hl : 0 < av R.cost := by linarith [R.minimum,log_two_gt_d9]
  by_cases ht : 0 ≤ t
  · have h := Grid.mono (g := fun e => t*(if t < radius R e then (1:ℝ) else 0))
      (k := radius R) (fun e => by split <;> linarith [radius_nonneg R e])
    rw [scale] at h
    linarith only [h,mul_le_mul_of_nonneg_left small ht,radius_mean R,
      R.minimum,log_two_gt_d9]
  · linarith

variable {U T P : Type} [Fintype U] [Nonempty U] [DecidableEq U]
  [Fintype P] [Nonempty P] [Fintype T] [DecidableEq T]

theorem cost_of_profile (R : Transport.Certificate E I) (G : Regular U P) (A : Tree U T)
    (m : ℕ) (cut : ℕ → U × P → ℝ) (q : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (rates : ∀ i, q (i+1) = av (cut i))
    (hn : ∀ i e, 0 ≤ cut i e)
    (last : ∀ e, bits G A e ≤ 20 ∨ ∃ i < m, 1 ≤ cut i e ∧ bits G A e ≤ 40*(2:ℝ)^i)
    (exits : ∑ v, exitOf G A v ≤ total m (fun i => q (i+1)))
    (h : total m (fun i => q (i+1)) ≤ 1/2 + 216*D*av R.cost) :
    mapCost G A ≤ (50+6500*D)*av R.cost := by
  have hr := refinement cut (fun e => (1/20)*bits G A e) m hn (fun e => by
    rcases last e with a|⟨i,hi,hc,he⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨i,hi,hc,by linarith⟩)
  have eq : av (bits G A) = (log 2)⁻¹ * structural G A := by
    unfold bits structural
    simp_rw [div_eq_inv_mul]
    rw [scale,av_add,Grid.const]
  rw [scale,eq] at hr
  have hl : 0 < log 2 := by linarith [log_two_gt_d9]
  let C := total m (fun i => q (i+1))
  have hp : 0 ≤ C := sum_nonneg fun i _ => mul_nonneg (by positivity) (by change 0 ≤ q (i+1); rw [rates]; exact Grid.nonneg (hn i))
  have hs : (log 2)⁻¹ * structural G A ≤ 20 + 40*C := by
    unfold C total
    simp_rw [rates]
    linarith only [hr]
  have a := (inv_mul_le_iff₀ hl).mp hs
  have c : mapCost G A ≤ 1+21*log 2+42*log 2*C := by
    linarith only [structural_upper G A,a,mul_le_mul_of_nonneg_left exits hl.le]
  have b : mapCost G A ≤ 16+30*C := by
    linarith only [c,log_two_lt_d9,mul_le_mul_of_nonneg_right log_two_lt_d9.le hp,hp]
  change C ≤ _ at h
  linarith only [b,h,R.minimum,log_two_gt_d9,mul_nonneg hD (hl.le.trans R.minimum)]

/-- A conditional constant-factor theorem for the full hierarchical cost.
The progress hypothesis must be established for the actual output cuts. -/
theorem constant_cost (R : Transport.Certificate E I) (G : Regular U P) (A : Tree U T)
    (m : ℕ) (cut : ℕ → U × P → ℝ) (q : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (start : q 0 = 1) (rates : ∀ i, q (i+1) = av (cut i))
    (hn : ∀ i e, 0 ≤ cut i e)
    (last : ∀ e, bits G A e ≤ 20 ∨ ∃ i < m, 1 ≤ cut i e ∧ bits G A e ≤ 40*(2:ℝ)^i)
    (exits : ∑ v, exitOf G A v ≤ total m (fun i => q (i+1)))
    (step : ∀ i < m, (q (i+1))^2 ≤ D*tailAt (radius R) i*q i) :
    mapCost G A ≤ (50+6500*D)*av R.cost := by
  have hq : ∀ i, 0 ≤ q i := by
    rintro (_|i)
    · rw [start]; norm_num
    · rw [rates]; exact Grid.nonneg (hn i)
  have h := constant_profile R m q D hD start hq step
  exact cost_of_profile R G A m cut q D hD rates hn last exits h

end MapEquation.Walk
