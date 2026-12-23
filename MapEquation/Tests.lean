import MapEquation.Profiles

/-! From an arbitrary colouring (also inside cells) to one fractional
binary choice at each source vertex. Dummies can be replicated to use
a common type D. This is only an identity of finite averages. -/
noncomputable section
namespace MapEquation.Grid
open Real Finset
set_option linter.unusedSectionVars false
variable {X D S V E : Type*} [Fintype X] [Nonempty X] [Fintype D] [Nonempty D]
    [Fintype S] [DecidableEq S]
abbrev Board (X D S : Type*) := X → X → D → S

open scoped Classical in
def chooseRow (g : Board X D S) (i j : X) (k : D) : ℝ :=
  if freq (flip g) j (g i j k) ≤ freq g i (g i j k) then 1 else 0

def bias (g : Board X D S) := mean (chooseRow g)
def axis (g : Board X D S) (b : Bool) := if b then flip g else g
def owner (g : Board X D S) (b : Bool) :=
  if b then comp (chooseRow g) else chooseRow g

theorem choose_unit (g : Board X D S) (i j : X) (k : D) :
    0 ≤ chooseRow g i j k ∧ chooseRow g i j k ≤ 1 := by
  unfold chooseRow; split <;> norm_num

def Fits (M : ℝ) (μ : S → ℝ) (g : Board X D S) :=
  ∀ s, mean (mass g s) ≤ M * μ s

variable {M : ℝ} {μ : S → ℝ} {g k : Board X D S}

theorem valid_axis (hg : Fits M μ g) (b : Bool) (i : X) :
    Valid M (size X) μ (freq (axis g b) i)
      (credit (axis g b) (owner g b) i) (line (owner g b) i) := by
  apply valid_line
  · intro x y z
    cases b
    · exact choose_unit g x y z
    · change 0 ≤ 1 - chooseRow g y x z ∧ 1 - chooseRow g y x z ≤ 1
      constructor <;> linarith [(choose_unit g y x z).1, (choose_unit g y x z).2]
  · intro s
    cases b
    · exact hg s
    · exact (symm_mean (mass g s)).le.trans (hg s)
  · intro x y z
    cases b
    · change chooseRow g x y z < 1 → freq g x (g x y z) ≤ freq (flip g) y (g x y z)
      unfold chooseRow
      split
      · norm_num
      · exact fun _ => le_of_not_ge (by assumption)
    · change 1 - chooseRow g y x z < 1 → freq (flip g) x (g y x z) ≤ freq g y (g y x z)
      unfold chooseRow
      split
      · exact fun _ => by assumption
      · norm_num

def test (μ : S → ℝ) (g k : Board X D S) (a b : Bool) :=
  av fun i => ∑ s, -log (μ s) * (freq (axis g a) i s * freq (axis k b) i s)

def paired (μ : S → ℝ) (g k : Board X D S) (b : Bool) :=
  test μ g k false b + test μ g k true (!b)

theorem test_bound (hm : ∀ s, 0 < μ s) (hM : 1 ≤ M) (hg : Fits M μ g)
    (hk : Fits M μ k) (a b : Bool) :
    test μ g k a b ≤ log (size X) * dot (line (owner g a)) (line (owner k b)) +
      (log M + 5) := by
  have hq : 1 ≤ size X := by unfold size; exact_mod_cast Fintype.card_pos (α := X)
  have hh := mono fun i => agreement hm hM hq (valid_axis hg a i) (valid_axis hk b i)
  rw [av_add, scale, const] at hh
  exact hh

theorem paired_bound (hm : ∀ s, 0 < μ s) (hM : 1 ≤ M) (hg : Fits M μ g)
    (hk : Fits M μ k) (b : Bool) :
    paired μ g k b ≤ log (size X) * pairBound b (bias g) (bias k) + 2*(log M + 5) := by
  have hp (u : Board X D S) :
      Profile (line (owner u false)) (line (owner u true)) (bias u) :=
    profile (chooseRow u) (choose_unit u)
  have h := mul_le_mul_of_nonneg_left (pair_dot_bound (hp g) (hp k) b) (log_size X)
  have t := add_le_add (test_bound hm hM hg hk false b)
    (test_bound hm hM hg hk true (!b))
  unfold paired
  cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false,
    if_true] at h t ⊢ <;> linarith

structure Edge (V : Type*) where
  u : V
  v : V
  diff : u ≠ v
  sign : Bool

def prob (L R : V → Board X D S) (v : V) := midpoint (bias (L v)) (bias (R v))
def value (p : V → ℝ) (e : Edge V) := sat e.sign (p e.u) (p e.v)
def benefit (μ : S → ℝ) (L R : V → Board X D S) (e : Edge V) :=
  (paired μ (L e.u) (R e.u) false + paired μ (L e.v) (R e.v) false +
   paired μ (L e.u) (R e.v) e.sign + paired μ (L e.v) (R e.u) e.sign) / 8

theorem per_edge (hm : ∀ s, 0 < μ s) (hM : 1 ≤ M) {L R : V → Board X D S}
    (hl : ∀ v, Fits M μ (L v)) (hr : ∀ v, Fits M μ (R v)) (e : Edge V) :
    benefit μ L R e ≤ log (size X)/4 * (1 + value (prob L R) e) + (log M + 5) := by
  unfold benefit value prob
  have h := mul_le_mul_of_nonneg_left
    (four_tests e.sign (bias (L e.u)) (bias (R e.u)) (bias (L e.v)) (bias (R e.v)))
    (log_size X)
  linarith only [h, paired_bound hm hM (hl e.u) (hr e.u) false,
    paired_bound hm hM (hl e.v) (hr e.v) false,
    paired_bound hm hM (hl e.u) (hr e.v) e.sign,
    paired_bound hm hM (hl e.v) (hr e.u) e.sign]

variable [Fintype E] [Nonempty E]

def score2 (edges : E → Edge V) (p : V → ℝ) := av fun e => value p (edges e)

def saving (edges : E → Edge V) (μ : S → ℝ) (L R : V → Board X D S) :=
  av fun e => benefit μ L R (edges e)

theorem fractional (edges : E → Edge V) (hm : ∀ s, 0 < μ s) (hM : 1 ≤ M)
    {L R : V → Board X D S} (hl : ∀ v, Fits M μ (L v)) (hr : ∀ v, Fits M μ (R v)) :
    saving edges μ L R ≤ log (size X)/4 * (1 + score2 edges (prob L R)) + (log M + 5) := by
  have h := mono fun e => per_edge hm hM hl hr (edges e)
  rw [av_add, scale, av_add, const, const] at h
  exact h

end MapEquation.Grid
