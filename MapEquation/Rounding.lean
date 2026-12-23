import MapEquation.Tests

noncomputable section
namespace MapEquation.Grid
open Real Finset
set_option linter.unusedSectionVars false
variable {V E X D S : Type*} [Fintype E] [Nonempty E]

def integral (p : V → ℝ) := ∀ v, p v = 0 ∨ p v = 1

section
variable [DecidableEq V]

def setAt (p : V → ℝ) (v : V) (a : ℝ) (w : V) := if w = v then a else p w

theorem split_score (edges : E → Edge V) (p : V → ℝ) (v : V) :
    score2 edges p = (1 - p v) * score2 edges (setAt p v 0) +
      p v * score2 edges (setAt p v 1) := by
  unfold score2
  rw [← scale, ← scale, ← av_add]
  congr 1
  funext i
  have hn := (edges i).diff
  unfold value sat setAt
  by_cases hu : (edges i).u = v
  · have hv : (edges i).v ≠ v := fun he => hn (hu.trans he.symm)
    simp only [hu, hv, if_false, if_true]
    split <;> ring
  · by_cases hv : (edges i).v = v
    · simp only [hu, hv, if_false, if_true]
      split <;> ring
    · simp only [hu, hv, if_false]
      ring

theorem make_integral (edges : E → Edge V) (s : Finset V) (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    ∃ q, score2 edges p ≤ score2 edges q ∧
      (∀ v ∈ s, q v = 0 ∨ q v = 1) ∧ ∀ v ∉ s, q v = p v := by
  induction s using Finset.induction_on generalizing p with
  | empty => exact ⟨p, le_rfl, by simp, by simp⟩
  | @insert v s hvs ih =>
    have pick : ∃ a : ℝ, (a = 0 ∨ a = 1) ∧ score2 edges p ≤ score2 edges (setAt p v a) := by
      rcases le_total (score2 edges (setAt p v 0)) (score2 edges (setAt p v 1)) with h|h
      · exact ⟨1, Or.inr rfl, by linarith only [split_score edges p v,
          mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hp v).2)]⟩
      · exact ⟨0, Or.inl rfl, by linarith only [split_score edges p v,
          mul_le_mul_of_nonneg_left h (hp v).1]⟩
    obtain ⟨a, ha, hs⟩ := pick
    have ht (w : V) : 0 ≤ setAt p v a w ∧ setAt p v a w ≤ 1 := by
      unfold setAt
      split
      · rcases ha with h|h <;> simp [h]
      · exact hp w
    obtain ⟨q, hq, hq1, hq2⟩ := ih _ ht
    refine ⟨q, hs.trans hq, ?_, ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|h
      · simpa [hq2 _ hvs, setAt] using ha
      · exact hq1 w h
    · intro w hw
      simp only [mem_insert, not_or] at hw
      simp [hq2 w hw.2, setAt, hw.1]
end

variable [Fintype X] [Nonempty X] [Fintype D] [Nonempty D] [Fintype S] [DecidableEq S]

theorem sound [Fintype V] (edges : E → Edge V) {μ : S → ℝ} {M : ℝ}
    (hm : ∀ s, 0 < μ s) (hM : 1 ≤ M)
    {L R : V → Board X D S} (hl : ∀ v, Fits M μ (L v)) (hr : ∀ v, Fits M μ (R v)) :
    ∃ p, integral p ∧ saving edges μ L R ≤
      log (size X)/4 * (1 + score2 edges p) + (log M + 5) := by
  classical
  have unit (g : Board X D S) : 0 ≤ bias g ∧ bias g ≤ 1 :=
    (profile (chooseRow g) (choose_unit g)).unit
  have hp (v : V) : 0 ≤ prob L R v ∧ prob L R v ≤ 1 := by
    unfold prob midpoint
    constructor <;> linarith [(unit (L v)).1, (unit (L v)).2, (unit (R v)).1, (unit (R v)).2]
  obtain ⟨q, h, hq, _⟩ := make_integral edges univ _ hp
  refine ⟨q, fun v => hq v (mem_univ _), (fractional edges hm hM hl hr).trans ?_⟩
  linarith [mul_le_mul_of_nonneg_left h (log_size X)]

variable [DecidableEq X]

def uniform (X : Type*) [Fintype X] (_ : X) := (size X)⁻¹

def readAxis (D : Type*) (a : ℝ) : Board X D X := fun i j _ => if a = 1 then i else j

theorem free_test (g k : Board X D X) (a b : Bool) :
    0 ≤ test (uniform X) g k a b := by
  have h (f : Board X D X) (i s : X) : 0 ≤ freq f i s := by
    apply line_nn
    intro x y z
    unfold mass; split <;> norm_num
  apply nonneg; intro i
  apply sum_nonneg; intro s _
  rw [uniform, log_inv, neg_neg]
  exact mul_nonneg (log_size X) (mul_nonneg (h _ _ _) (h _ _ _))

theorem forced_test {g k : Board X D X} {a b : Bool}
    (hg : ∀ i j z, axis g a i j z = i) (hk : ∀ i j z, axis k b i j z = i) :
    test (uniform X) g k a b = log (size X) := by
  have he {f : Board X D X} {u : Bool} (h : ∀ i j z, axis f u i j z = i) (i s : X) :
      freq (axis f u) i s = if i = s then 1 else 0 := by
    unfold freq line mass
    simp only [h, const]
  unfold test
  simp [he hg, he hk, uniform]

include D in
theorem honest_pair (a b : ℝ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (t : Bool) :
    log (size X) * sat t a b ≤ paired (uniform X) (readAxis D a) (readAxis D b) t := by
  have step {g k : Board X D X} {u v : Bool} {s : ℝ}
      (h : s = 0 ∨ s = 1 ∧ ((∀ i j z, axis g false i j z = i) ∧
        (∀ i j z, axis k u i j z = i) ∨ (∀ i j z, axis g true i j z = i) ∧
        (∀ i j z, axis k v i j z = i))) :
      log (size X) * s ≤ test (uniform X) g k false u + test (uniform X) g k true v := by
    rcases h with rfl|⟨rfl,⟨h1,h2⟩|⟨h1,h2⟩⟩
    · rw [mul_zero]; exact add_nonneg (free_test _ _ _ _) (free_test _ _ _ _)
    · rw [mul_one, forced_test h1 h2]; exact le_add_of_nonneg_right (free_test _ _ _ _)
    · rw [mul_one, forced_test h1 h2]; exact le_add_of_nonneg_left (free_test _ _ _ _)
  apply step
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> cases t <;>
    simp [sat, axis, flip, readAxis]

theorem complete (edges : E → Edge V) (p : V → ℝ) (hp : integral p) :
    log (size X)/4 * (1 + score2 edges p) ≤
      saving edges (uniform X) (fun v => readAxis D (p v)) (fun v => readAxis D (p v)) := by
  have self (v : V) : sat false (p v) (p v) = 1 := by
    rcases hp v with h|h <;> simp [sat,h]
  unfold saving score2
  conv_lhs => rhs; lhs; rw [← const (X := E) 1]
  rw [← av_add, ← scale]
  apply mono
  intro i
  let e := edges i
  have h (v w : V) := honest_pair (X := X) (D := D) _ _ (hp v) (hp w)
  have hs : sat e.sign (p e.v) (p e.u) = sat e.sign (p e.u) (p e.v) := by
    unfold sat; split <;> ring
  have h1 := h e.u e.u false
  have h2 := h e.v e.v false
  have h3 := h e.v e.u e.sign
  rw [self] at h1 h2
  rw [hs] at h3
  unfold benefit value
  dsimp only [e] at *
  linarith only [h1,h2,h3,h (edges i).u (edges i).v (edges i).sign]

end MapEquation.Grid
