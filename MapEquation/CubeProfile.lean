module

public import MapEquation.Depth

/-! Combinatorial form of the entropy bound on a cube with arbitrary
fiber sizes. Directed internal endpoint counts are averaged within
each direction before summing over directions. -/
@[expose] public noncomputable section
namespace MapEquation.Depth
open Finset Real

theorem doubled (x : ℝ) (hx : 0 ≤ x) : f (x+x) = 2*f x + (2*log 2)*x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,f]
  unfold f
  rw [← two_mul,log_mul (by norm_num) h.ne']
  ring

theorem binary_mix {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (da : d ≤ 2*a) (db : d ≤ 2*b) :
    f a + f b + log 2 * d ≤ f (a+b) := by
  have hl : (0:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  rcases le_total a b with h|h
  · have ht := Ports.count_monotone ha (show (0:ℝ) ≤ 0 from le_rfl) ha h
    rw [zero_add, zero_add, doubled _ ha] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left da hl]
  · have ht := Ports.count_monotone hb (show (0:ℝ) ≤ 0 from le_rfl) hb h
    rw [zero_add, zero_add, doubled _ hb,add_comm b a] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left db hl]

/-- The coordinates are split in any order. Every matching in the
new direction contributes at most twice the smaller endpoint count. -/
inductive CubeCount : ℕ → ℝ → ℝ → Prop where
  | fiber {n : ℝ} (integral : n = 0 ∨ 1 ≤ n) : CubeCount 0 n 0
  | split {q : ℕ} {a b u v d : ℝ} (left : CubeCount q a u) (right : CubeCount q b v)
      (ha : d ≤ 2*a) (hb : d ≤ 2*b) : CubeCount (q+1) (a+b) (u+v+d)

theorem cube_entropy {q : ℕ} {s internal : ℝ} (h : CubeCount q s internal) :
    0 ≤ s ∧ log 2 * internal ≤ f s := by
  induction h with
  | @fiber n hn =>
    rcases hn with h|h
    · simp [h,f]
    · have hh : 0 ≤ n := by linarith
      rw [mul_zero]
      exact ⟨hh,mul_nonneg hh (log_nonneg h)⟩
  | split _ _ da db a b =>
    exact ⟨add_nonneg a.1 b.1,by linarith only [a.2,b.2,binary_mix a.1 b.1 da db]⟩

theorem direction_loss (w u : ℕ → ℝ) (r : ℕ) {s z : ℝ}
    (hz : 0 ≤ z) (hw : ∀ i < 2*r, z ≤ w i) (hu : ∀ i < 2*r, u i ≤ s)
    (hs : ∑ i ∈ range (2*r), u i ≤ (r:ℝ)*s) :
    z * (r:ℝ) * s ≤ ∑ i ∈ range (2*r), w i * (s - u i) := by
  have h := sum_le_sum (s := range (2*r)) fun i hi =>
    mul_le_mul_of_nonneg_right (hw i (mem_range.mp hi)) (sub_nonneg.mpr (hu i (mem_range.mp hi)))
  rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_left hs hz]

theorem profile_constant {q r s D b : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s) (hd : D ≤ 19*q^2) (hb : q^2/(4*r^2) * r * s ≤ b) :
    D*s/(76*r) ≤ b := by
  have h := mul_le_mul_of_nonneg_right hd hs
  apply le_trans _ hb
  field_simp
  linarith

end MapEquation.Depth
