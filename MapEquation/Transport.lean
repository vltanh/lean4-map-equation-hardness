import MapEquation.Comparison

/-! Finite estimates for changing hierarchies. The sample space is the
directed edges, so no regularity or expansion is assumed. -/
noncomputable section
namespace MapEquation.Transport
open Finset Real Grid
open scoped Classical

variable {E I : Type*} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]

/-- Rate counts along a downward or upward segment, ending at a vertex.
Book use dominates the incoming rate and the next symbol rate. -/
inductive Trace : ℝ → ℝ → ℝ → Prop where
  | stop {w d : ℝ} (hd : 0 < d) (hw : d ≤ w) : Trace w d (log w - log d)
  | step {w r u d c : ℝ} (hr : 0 < r) (hw : r ≤ w) (hu : r ≤ u)
      (tail : Trace u d c) : Trace w d (log w - log r + c)

theorem telescope {w d c : ℝ} (h : Trace w d c) :
    log w - log d ≤ c ∧ 0 ≤ c := by
  induction h with
  | stop hd hw => exact ⟨le_rfl, sub_nonneg.mpr (log_le_log hd hw)⟩
  | step hr hw hu _ ih =>
    constructor <;> linarith [log_le_log hr hw, log_le_log hr hu, ih.1, ih.2]

theorem log_average (x : E → ℝ) (hx : ∀ e, 0 < x e) {a : ℝ} (ha : 0 < a)
    (h : av x ≤ a) : av (fun e => log (x e)) ≤ log a := by
  have b := Grid.mono (X := E) (g := fun e => log (x e))
    (k := fun e => (1/a) * x e - 1 + log a) (by
      intro e
      have t := log_le_sub_one_of_pos (div_pos (hx e) ha)
      rw [log_div (hx e).ne' ha.ne', div_eq_inv_mul] at t
      simp only [one_div]
      linarith)
  rw [av_add, av_sub, scale, Grid.const, Grid.const] at b
  have u : (1/a) * av x ≤ 1 := by
    rw [one_div, ← div_eq_inv_mul]
    exact (div_le_one ha).mpr h
  linarith

def weight (j : ℕ) : ℝ := 1 / (((j:ℝ)+1)*(j+2))

theorem weight_sum (n : ℕ) : ∑ j ∈ range n, weight j ≤ 1 := by
  have he (j : ℕ) : weight j = 1/((j:ℝ)+1) - 1/(((j+1:ℕ):ℝ)+1) := by
    unfold weight
    push_cast
    have : 0 < (j:ℝ)+1 := by positivity
    have : 0 < (j:ℝ)+2 := by positivity
    field_simp
    ring
  simp_rw [he]
  rw [sum_range_sub' (fun j => 1 / ((j:ℝ)+1))]
  simp; positivity

/-- If the total inflation in each scale class is at most the size of
the sample space, its average log costs only twice the log mean scale. -/
theorem scale_entropy (k : E → ℕ) (x : E → ℝ) (n : ℕ)
    (hn : ∀ e, k e < n) (hx : ∀ e, 0 < x e)
    (budget : ∀ j, (∑ e with k e = j, x e) ≤ size E) :
    av (fun e => log (x e)) ≤ 2 * log (av (fun e => (k e : ℝ)) + 2) := by
  let y e := weight (k e) * x e
  have by1 : av y ≤ 1 := by
    unfold av
    rw [div_le_iff₀ (size_pos E), one_mul,
      ← sum_fiberwise_of_maps_to (s := univ) (t := range n) (g := k)
        (fun e _ => mem_range.mpr (hn e))]
    calc
      _ ≤ ∑ j ∈ range n, weight j * size E := by
        refine sum_le_sum fun j _ => ?_
        apply le_trans _ (mul_le_mul_of_nonneg_left (budget j)
          (show 0 ≤ weight j by unfold weight; positivity))
        rw [mul_sum]
        exact le_of_eq (sum_congr rfl fun e he => by unfold y; rw [(mem_filter.mp he).2])
      _ ≤ size E := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (size_pos E).le (weight_sum _)
  have hy (e) : 0 < y e := mul_pos (by unfold weight; positivity) (hx e)
  have b := log_average y hy zero_lt_one by1
  rw [log_one] at b
  let z (e : E) := (k e:ℝ) + 2
  have hz (e) : 0 < z e := by unfold z; positivity
  have ha : av z = av (fun e => (k e:ℝ)) + 2 := by unfold z; rw [av_add, Grid.const]
  have hpos : 0 < av z := by rw [ha]; linarith [Grid.nonneg (g := fun e => (k e:ℝ)) (by intros; positivity)]
  have jens := log_average z hz hpos le_rfl
  have u := Grid.mono (g := fun e => log (x e))
    (k := fun e => log (y e) + 2 * log (z e)) (by
      intro e
      dsimp only [y,weight,z]
      rw [log_mul (by positivity) (hx e).ne', log_div one_ne_zero (by positivity),
        log_one, log_mul (by positivity) (by positivity)]
      linarith [log_le_log (show 0 < (k e:ℝ)+1 by positivity)
        (show (k e:ℝ)+1 ≤ (k e:ℝ)+2 by linarith)])
  rw [av_add, scale] at u
  rw [← ha]
  linarith


def load (p : E → I) (v : I) : ℝ := (univ.filter fun e => p e = v).card

omit [Nonempty E] [Fintype I] in
theorem load_pos (p : E → I) (e : E) : 0 < load p (p e) := by
  unfold load
  rw [Nat.cast_pos, card_pos]
  exact ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

omit [Nonempty E] in
theorem level_budget (p : E → I) (k : I → ℕ) (s : I → ℝ)
    (hs : ∀ v, 0 < s v) (disj : ∀ j, (∑ v with k v = j, s v) ≤ size E) (j : ℕ) :
    (∑ e with k (p e) = j, s (p e) / load p (p e)) ≤ size E := by
  rw [← sum_fiberwise_of_maps_to (g := p) (t := univ.filter fun v => k v = j)
    (s := univ.filter fun e => k (p e) = j) (fun e he =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)]
  apply le_trans _ (disj j)
  refine sum_le_sum fun v hv => ?_
  have h : ((univ.filter fun e => k (p e) = j).filter fun e => p e = v) =
      (univ.filter fun e => p e = v) := by
    ext e; simp only [mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun h => by rw [h]; exact (mem_filter.mp hv).2
  rw [h]
  calc
    _ = ∑ _e ∈ univ.filter (fun e => p e = v), s v / load p v :=
      sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
    _ ≤ s v := by
      rw [sum_const, nsmul_eq_mul]
      change load p v * (s v / load p v) ≤ s v
      by_cases hz : load p v = 0
      · simp [hz,(hs v).le]
      rw [mul_div_cancel₀ _ hz]

/-- A pivot is selected in each centroid piece of the book tree. Its
load counts the oriented edges first separated at this pivot. -/
theorem centroid_bound (p : E → I) (k : I → ℕ) (s w : I → ℝ)
    (degree cost : E → ℝ) (n : ℕ) (hn : ∀ i, k i < n)
    (hs : ∀ i, 0 < s i) (disj : ∀ j, (∑ v with k v = j, s v) ≤ size E)
    (capacity : ∀ i, load p i ≤ w i)
    (routes : ∀ e, ∃ c, Trace (w (p e)) (degree e) c ∧ c ≤ cost e) :
    av (fun e => log (s (p e)) - log (degree e)) ≤
    av cost + 2 * log (av (fun e => (k (p e) : ℝ)) + 2) := by
  have hb := scale_entropy (fun e => k (p e)) (fun e => s (p e) / load p (p e)) n
    (fun e => hn _) (fun e => div_pos (hs _) (load_pos p e)) (level_budget p k s hs disj)
  have h := Grid.mono (g := fun e => log (s (p e)) - log (degree e))
    (k := fun e => cost e + log (s (p e) / load p (p e))) (by
      intro e
      obtain ⟨c,hc,hu⟩ := routes e
      dsimp only
      rw [log_div (hs _).ne' (load_pos p e).ne']
      linarith only [(telescope hc).1,hu,log_le_log (load_pos p e) (capacity _)])
  rw [av_add] at h
  exact h.trans (add_le_add le_rfl hb)

/-- Eliminate the dependence on the unknown mean log volume. Here
S is mean log volume minus mean log degree, and D is mean log degree. -/
theorem explicit_centroid {S L D K : ℝ} (hd : D ≤ L) (hl : 0 ≤ L)
    (hk : 0 ≤ K) (hk' : K ≤ 2*(S+D))
    (h : S ≤ L + 2*log (K+2)) :
    S ≤ L + 2*log (8*L+34) ∧ S ≤ 2*L+16 := by
  have ha : 0 < K+2 := by linarith
  have u := log_le_sub_one_of_pos (show 0 < (K+2)/16 by positivity)
  rw [log_div ha.ne' (by norm_num), show (16:ℝ) = 2^4 by norm_num, log_pow] at u
  norm_num at u
  have b : S ≤ 2*L+16 := by linarith [log_two_lt_d9]
  refine ⟨?_,b⟩
  linarith [log_le_log ha (show K+2 ≤ 8*L+34 by linarith)]

end MapEquation.Transport
