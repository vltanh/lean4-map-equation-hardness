import MapEquation.Regular

/-! A finite rank inequality and a depth-independent comparison between
the multilevel map equation and hierarchical structural entropy. -/
noncomputable section
namespace MapEquation.Hier
open Real Finset Grid
set_option linter.unusedSectionVars false
open scoped Classical

variable {T : Type*}

def tail (A : Finset T) (m d : T → ℝ) (v : T) :=
  ∑ w ∈ A, if m v ≤ m w then d w else 0

theorem tail_self {A : Finset T} {m d : T → ℝ} (hd : ∀ w, 0 ≤ d w)
    {v : T} (hv : v ∈ A) : d v ≤ tail A m d v := by
  have h (w : T) : 0 ≤ if m v ≤ m w then d w else 0 := by split; exact hd w; exact le_rfl
  simpa using single_le_sum (s := A) (fun w _ => h w) hv

theorem tail_mono {A B : Finset T} {m d : T → ℝ} (hd : ∀ w, 0 ≤ d w)
    (hab : A ⊆ B) (v : T) : tail A m d v ≤ tail B m d v := by
  apply sum_le_sum_of_subset_of_nonneg hab
  intro w _ _
  split; exact hd w; exact le_rfl

/-- Right-endpoint sum for the log quantile. Ties and zero weights are allowed. -/
theorem tail_log (A : Finset T) (m d : T → ℝ) (hd : ∀ w, 0 ≤ d w) :
    f (∑ v ∈ A, d v) - (∑ v ∈ A, d v) ≤ ∑ v ∈ A, d v * log (tail A m d v) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he|hp
    · simp [he,f]
    obtain ⟨v,hv,hm⟩ := exists_min_image A m hp
    let B := A.erase v
    have hs : B ⊂ A := erase_ssubset hv
    have ih' := ih B hs
    have ht : tail A m d v = ∑ w ∈ A, d w := by
      exact sum_congr rfl fun w hw => if_pos (hm w hw)
    have inc : (∑ w ∈ B, d w * log (tail B m d w)) ≤ ∑ w ∈ B, d w * log (tail A m d w) := by
      refine sum_le_sum fun w hw => ?_
      rcases (hd w).eq_or_lt with he|he
      · simp [← he]
      exact mul_le_mul_of_nonneg_left (log_le_log
        (he.trans_le (tail_self hd hw)) (tail_mono hd hs.1 w)) he.le
    have ha : (∑ w ∈ B, d w) + d v = ∑ w ∈ A, d w := sum_erase_add _ _ hv
    have hb : 0 ≤ ∑ w ∈ B, d w := sum_nonneg fun w _ => hd w
    rw [← sum_erase_add _ (fun w => d w * log (tail A m d w)) hv, ht]
    change _ ≤ (∑ w ∈ B, d w * log (tail A m d w)) + _
    rcases (show 0 ≤ ∑ w ∈ A, d w by linarith [hd v]).eq_or_lt with hz|hz
    · have hzb : (∑ w ∈ B, d w) = 0 := by linarith [hd v]
      rw [hzb] at ih'
      simp only [← hz, f, log_zero, mul_zero] at ih' ⊢
      linarith
    have htang := tangent hz hb
    unfold price at htang
    have e := congrArg (· * log (∑ w ∈ A, d w)) ha
    unfold f at *
    linarith

/-- A book is used at rate 2e+d where e is its outward flow and d
is the probability that this book is the least common ancestor. -/
def charge (e d : ℝ) := f (2*e+d) - 2*f e

theorem book {e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d) :
    d * log (2*e+d) ≤ charge e d := by
  rcases he.eq_or_lt with h|h
  · simp [← h, charge, f]
  have hh := mul_le_mul_of_nonneg_left (log_le_log h (by linarith : e ≤ 2*e+d)) he
  unfold charge f
  linarith

variable [Fintype T]

/-- Algebraic comparison for the probability law of the least common ancestor. -/
theorem compare {m e d : T → ℝ} {γ : ℝ} (hg : 0 < γ) (h1 : γ ≤ 1)
    (hm : ∀ v, 0 < m v ∧ m v ≤ 1) (he : ∀ v, 0 ≤ e v)
    (hd : ∀ v, 0 ≤ d v) (hs : ∑ v, d v = 1)
    (expansion : ∀ v, γ * m v * (1-m v) ≤ e v)
    (order : ∀ v, tail univ m d v ≤ 1 - m v + e v + d v) :
    (∑ v, d v * log (m v)) + log γ - 1 ≤ ∑ v, charge (e v) (d v) := by
  have h (v : T) : d v * log (m v) + d v * log γ + d v * log (tail univ m d v)
      ≤ charge (e v) (d v) := by
    apply le_trans _ (book (he v) (hd v))
    rcases (hd v).eq_or_lt with hz|hz
    · simp [← hz]
    have hgm := mul_pos hg (hm v).1
    have hu : γ * m v ≤ 1 := (mul_le_of_le_one_right hg.le (hm v).2).trans h1
    have hh : γ * m v * tail univ m d v ≤ 2*e v + d v := by
      have ht := mul_le_mul_of_nonneg_left (order v) hgm.le
      linarith only [ht, expansion v, mul_le_of_le_one_left (he v) hu,
        mul_le_of_le_one_left hz.le hu]
    have hp : 0 < tail univ m d v := hz.trans_le (tail_self hd (mem_univ _))
    have hl := log_le_log (mul_pos hgm hp) hh
    rw [log_mul hgm.ne' hp.ne', log_mul hg.ne' (hm v).1.ne'] at hl
    linarith only [mul_le_mul_of_nonneg_left hl hz.le]
  have hw := sum_le_sum (s := univ) fun v _ => h v
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hs, one_mul] at hw
  have ht := tail_log univ m d hd
  rw [hs, f, log_one] at ht
  linarith

end MapEquation.Hier
