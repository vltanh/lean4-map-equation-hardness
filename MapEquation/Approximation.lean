import MapEquation.Ports

/-! Assemble the random-step estimates and finite separator selection.
The witnesses are finite data extracted from a code and a separator algorithm.
Their construction and the complexity analysis are in the paper. -/
noncomputable section
namespace MapEquation.Transport
open Finset Grid Real
variable {E I : Type*} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]

/-- Here s is the volume of a centroid piece, degree is the degree
of the destination, cost is the total code length per directed edge. -/
structure Certificate (E I : Type*) [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I] where
  pivot : E → I
  k : I → ℕ
  s : I → ℝ
  w : I → ℝ
  degree : E → ℝ
  cost : E → ℝ
  levels : ℕ
  bounded : ∀ i, k i < levels
  positive : ∀ i, 0 < s i
  bin : ∀ i, (k i : ℝ) ≤ 2 * log (s i)
  disj : ∀ j, (∑ v with k v = j, s v) ≤ size E
  capacity : ∀ i, load pivot i ≤ w i
  suffixes : ∀ e, ∃ c, Trace (w (pivot e)) (degree e) c ∧ c ≤ cost e
  entropy : av (fun e => log (degree e)) ≤ av cost
  minimum : log 2 ≤ av cost

def radius (B : Certificate E I) (e : E) := 2 * log (B.s (B.pivot e))

theorem radius_nonneg (B : Certificate E I) (e : E) : 0 ≤ radius B e :=
  le_trans (Nat.cast_nonneg _) (B.bin _)

theorem radius_mean (B : Certificate E I) :
    av (radius B) ≤ 6 * av B.cost + 32 := by
  let f := fun e => log (B.s (B.pivot e))
  let d := fun e => log (B.degree e)
  let k := fun e => (B.k (B.pivot e):ℝ)
  have h := centroid_bound B.pivot B.k B.s B.w B.degree B.cost B.levels
    B.bounded B.positive B.disj B.capacity B.suffixes
  rw [av_sub] at h
  have hk := Grid.mono (g := k) (k := fun e => 2*f e) (fun e => B.bin _)
  rw [scale] at hk
  have hc := (explicit_centroid (K := av k) (D := av d) (S := av f - av d)
    B.entropy (by linarith [B.minimum, log_two_gt_d9])
    (Grid.nonneg fun _ => Nat.cast_nonneg _) (by linarith only [hk]) h).2
  have he : av (radius B) = 2 * av f := scale 2 f
  have hd : av d ≤ av B.cost := B.entropy
  linarith only [he,hc,hd]

/-- A feasible code of minimum candidate cost is within a factor
(10 + 108 A) H / m of *any* reference hierarchy with the given data.
For m of order log log n, H of order log n and bounded A this is sublogarithmic. -/
theorem sublog (B : Certificate E I) (m : ℕ) (hm : 0 < m)
    (cut flat : ℕ → ℝ) (A H : ℝ) (ha : 0 ≤ A)
    (room : (m:ℝ) * (2:ℝ)^m ≤ H)
    (separator : ∀ i < m, cut i ≤ A * ((2:ℝ)^i * tailAt (radius B) i))
    (code : ∀ i < m, flat i ≤ (2:ℝ)^m + 4 + H * cut i) :
    ∃ i < m, flat i ≤ ((10 + 108*A) * H / m) * av B.cost := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hh : 0 ≤ H := le_trans (by positivity) room
  obtain ⟨i,hi,hv⟩ := choose_scale (radius B) (radius_nonneg B) m hm
    cut flat A H (2^m+4) ha hh separator code
  refine ⟨i,hi,hv.trans ?_⟩
  have hpow : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have h0 := B.minimum
  have hmean : 2*av (radius B) ≤ 108*av B.cost := by
    linarith [radius_mean B,log_two_gt_d9]
  have hc : (m:ℝ)*(2^m+4) ≤ 10 * H * av B.cost := by
    have hc' : 5 ≤ 10 * av B.cost := by linarith [log_two_gt_d9]
    linarith only [room, mul_le_mul_of_nonneg_left hc' hh,
      mul_le_mul_of_nonneg_left hpow hm'.le]
  have hp := mul_le_mul_of_nonneg_left hmean (mul_nonneg ha hh)
  field_simp
  linarith only [hc,hp]

end MapEquation.Transport
