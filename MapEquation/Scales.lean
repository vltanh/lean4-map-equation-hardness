import MapEquation.Transport

/-! A geometric family of component bounds. Rates are normalized by the
number of directed edges. A threshold t in bits means at most 2^t vertices. -/
noncomputable section
namespace MapEquation.Transport
open Finset Grid Real
variable {E : Type*} [Fintype E] [Nonempty E]

def tailAt (r : E → ℝ) (i : ℕ) := av (fun e => if (2:ℝ)^i < r e then (1:ℝ) else 0)

theorem step_sum (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    (∑ i ∈ range m, (2:ℝ)^i * (if (2:ℝ)^i < r then (1:ℝ) else 0)) ≤ 2*r := by
  have aux (n : ℕ) :
      (∑ i ∈ range n, (2:ℝ)^i * (if (2:ℝ)^i < r then (1:ℝ) else 0)) ≤ 2^n-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      split <;> linarith [show (0:ℝ) ≤ 2^n by positivity]
  induction m with
  | zero => simp [hr]
  | succ m ih =>
    rw [sum_range_succ]
    split
    · linarith [aux m]
    · simpa using ih

theorem integrated_tail (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) (m : ℕ) :
    (∑ i ∈ range m, (2:ℝ)^i * tailAt r i) ≤ 2*av r := by
  unfold tailAt
  simp_rw [← scale]
  have h := Grid.mono (g := fun e => ∑ i ∈ range m, (2:ℝ)^i *
      (if (2:ℝ)^i < r e then (1:ℝ) else 0)) (k := fun e => 2*r e)
      (fun e => step_sum _ (hr e) m)
  apply le_trans _ h
  unfold av
  simp only [div_eq_mul_inv, ← sum_mul]; rw [sum_comm]

/-- The one-cut algorithm may use a different separator on each scale.
No joint nesting or access to an optimal tree is required. -/
theorem choose_scale (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) (m : ℕ) (hm : 0 < m)
    (cut cost : ℕ → ℝ) (A H B : ℝ) (ha : 0 ≤ A) (hh : 0 ≤ H)
    (approx : ∀ i < m, cut i ≤ A * ((2:ℝ)^i * tailAt r i))
    (flat : ∀ i < m, cost i ≤ B + H * cut i) :
    ∃ i < m, cost i ≤ B + H * (A * (2 * av r) / m) := by
  have h : ∑ i ∈ range m, cut i ≤ ∑ _i ∈ range m, A * (2*av r) / m := by
    calc
      _ ≤ ∑ i ∈ range m, A * ((2:ℝ)^i * tailAt r i) :=
        sum_le_sum fun i hi => approx i (mem_range.mp hi)
      _ ≤ A * (2*av r) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (integrated_tail r hr m) ha
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_range, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨i,hi,hc⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne') h
  exact ⟨i,mem_range.mp hi,(flat i (mem_range.mp hi)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hh))⟩

/-- The intersections of all coarser partitions keep a pair together up
to the largest scale that cuts it. -/
theorem refinement (cut : ℕ → E → ℝ) (r : E → ℝ) (m : ℕ)
    (hn : ∀ i e, 0 ≤ cut i e)
    (last : ∀ e, r e ≤ 1 ∨ ∃ i < m, 1 ≤ cut i e ∧ r e ≤ 2 * (2:ℝ)^i) :
    av r ≤ 1 + 2 * ∑ i ∈ range m, (2:ℝ)^i * av (cut i) := by
  let g (e : E) := ∑ i ∈ range m, (2:ℝ)^i * cut i e
  have ht (e : E) : r e ≤ 1 + 2*g e := by
    have hp : ∀ i ∈ range m, 0 ≤ (2:ℝ)^i * cut i e := fun i _ =>
      mul_nonneg (by positivity) (hn i e)
    unfold g
    rcases last e with h | ⟨i,hi,hc,hr⟩
    · linarith [sum_nonneg hp]
    · linarith [single_le_sum hp (mem_range.mpr hi),
        mul_le_mul_of_nonneg_left hc (show 0 ≤ (2:ℝ)^i by positivity)]
  have h := Grid.mono (g := r) (k := fun e => 1 + 2 * g e) ht
  rw [av_add,Grid.const,scale] at h
  suffices av g = ∑ i ∈ range m, (2:ℝ)^i * av (cut i) by rwa [← this]
  simp_rw [← scale]
  unfold g av
  simp only [div_eq_mul_inv, ← sum_mul]; rw [sum_comm]

theorem combine_scales (cut : ℕ → E → ℝ) (r t : E → ℝ) (m : ℕ)
    (hn : ∀ i e, 0 ≤ cut i e)
    (last : ∀ e, r e ≤ 1 ∨ ∃ i < m, 1 ≤ cut i e ∧ r e ≤ 2 * (2:ℝ)^i)
    (ht : ∀ e, 0 ≤ t e) {A : ℝ} (ha : 0 ≤ A)
    (cost : ∀ i < m, av (cut i) ≤ A * tailAt t i) :
    av r ≤ 1 + 4 * A * av t := by
  have b := sum_le_sum (s := range m) fun i hi =>
    mul_le_mul_of_nonneg_left (cost i (mem_range.mp hi)) (show 0 ≤ (2:ℝ)^i by positivity)
  simp_rw [mul_left_comm ((2:ℝ)^_) A] at b
  rw [← mul_sum] at b
  linarith only [refinement cut r m hn last,b,
    mul_le_mul_of_nonneg_left (integrated_tail t ht m) ha]

end MapEquation.Transport
