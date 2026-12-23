import MapEquation.MassCuts

/-! Two bounds on the collision probability of the ideal grid walk.
The coarse estimate decodes a binary assignment. The fine estimate
only uses the maximum size of a label. -/
noncomputable section
namespace MapEquation.Hier
open Real Finset Grid
set_option linter.unusedSectionVars false
variable {X D S V E : Type*} [Fintype X] [Nonempty X] [Fintype D] [Nonempty D]
    [Fintype S]

def LineBound (M q : ℝ) (μ : S → ℝ) (k b : ℝ) := ∀ {A B a t : S → ℝ} {r y : ℝ},
  Valid M q μ A a r → Valid M q μ B t y → ∑ s, A s * B s ≤ k * (r*y) + b

variable {M q θ k b : ℝ} {μ : S → ℝ}

theorem coarse (ht : 0 ≤ θ) (hu : ∀ s, M * μ s ≤ θ^2) :
    LineBound M q μ 1 (2*θ) := by
  intro A B a t r y u v
  have h (s : S) : A s * B s ≤ a s * t s + θ * B s + θ * A s := by
    have hx : A s - a s ≤ θ := by nlinarith [(u.wrong s).trans (hu s)]
    have hy : B s - t s ≤ θ := by nlinarith [(v.wrong s).trans (hu s)]
    linarith only [mul_le_mul_of_nonneg_right hx ((v.pos s).trans (v.le s)),
      mul_le_mul_of_nonneg_left hy (u.pos s), mul_le_mul_of_nonneg_left (u.le s) ht]
  have hsum := sum_le_sum (s := univ) fun s _ => h s
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, v.total, u.total] at hsum
  have dot : ∑ s, a s * t s ≤ r*y := by
    rw [← u.owned, ← v.owned, sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (single_le_sum (fun j _ => v.pos j) hi) (u.pos i)
  linarith

theorem fine (hu : ∀ s, q * (M * μ s) ≤ b) : LineBound M q μ 0 b := by
  intro A B a t r y u v
  have hh := sum_le_sum (s := univ) fun s _ => mul_le_mul_of_nonneg_right
    ((u.small s).trans (hu s)) ((v.pos s).trans (v.le s))
  rw [← mul_sum, v.total, mul_one] at hh
  simpa using hh

variable [DecidableEq S] {g h : Board X D S}

/-- Reuse the weighted experiment with constant weight -log(exp(-1)) = 1.
This parameter is only a weight encoding. Visits are always supplied separately. -/
def unitWeight (S : Type*) (_ : S) := Real.exp (-1)

theorem collision_test (H : LineBound M (size X) μ k b)
    (hg : Fits M μ g) (hh : Fits M μ h) (i j : Bool) :
    test (unitWeight S) g h i j ≤ k * dot (line (owner g i)) (line (owner h j)) + b := by
  have hu := Grid.mono fun z => H (valid_axis hg i z) (valid_axis hh j z)
  rw [av_add, scale, Grid.const] at hu
  simpa only [test, unitWeight, log_exp, neg_neg, one_mul] using hu

theorem collision_pair (H : LineBound M (size X) μ k b) (hk : 0 ≤ k)
    (hg : Fits M μ g) (hh : Fits M μ h) (i : Bool) :
    paired (unitWeight S) g h i ≤ k * pairBound i (bias g) (bias h) + 2*b := by
  have hp (u : Board X D S) :
      Profile (line (owner u false)) (line (owner u true)) (bias u) :=
    profile (chooseRow u) (choose_unit u)
  have hs := mul_le_mul_of_nonneg_left (pair_dot_bound (hp g) (hp h) i) hk
  have ht := add_le_add (collision_test H hg hh false i) (collision_test H hg hh true (!i))
  unfold paired
  cases i <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
    if_false, if_true] at hs ht ⊢ <;> linarith

variable [Fintype E] [Nonempty E] [Fintype V]
variable {L R : V → Board X D S}

def idealHit (edges : E → Edge V) (L R : V → Board X D S) :=
  saving edges (unitWeight S) L R

theorem collision_decode (edges : E → Edge V) (H : LineBound M (size X) μ k b)
    (hk : 0 ≤ k) (hl : ∀ v, Fits M μ (L v)) (hr : ∀ v, Fits M μ (R v)) :
    ∃ p, integral p ∧ idealHit edges L R ≤ k/4 * (1 + score2 edges p) + b := by
  classical
  have single (e : Edge V) : benefit (unitWeight S) L R e ≤
      k/4 * (1 + value (prob L R) e) + b := by
    unfold benefit value prob
    have ht := mul_le_mul_of_nonneg_left
      (four_tests e.sign (bias (L e.u)) (bias (R e.u)) (bias (L e.v)) (bias (R e.v))) hk
    linarith only [ht, collision_pair H hk (hl e.u) (hr e.u) false,
      collision_pair H hk (hl e.v) (hr e.v) false, collision_pair H hk (hl e.u) (hr e.v)
      e.sign, collision_pair H hk (hl e.v) (hr e.u) e.sign]
  have hs := Grid.mono fun e => single (edges e)
  rw [av_add, scale, av_add, Grid.const, Grid.const] at hs
  have unit (g : Board X D S) : 0 ≤ bias g ∧ bias g ≤ 1 :=
    (profile (chooseRow g) (choose_unit g)).unit
  have hp (v : V) : 0 ≤ prob L R v ∧ prob L R v ≤ 1 := by
    unfold prob Grid.midpoint
    constructor <;> linarith [(unit (L v)).1, (unit (L v)).2, (unit (R v)).1, (unit (R v)).2]
  obtain ⟨p, h, hq, _⟩ := make_integral edges univ _ hp
  refine ⟨p, fun v => hq v (mem_univ _), ?_⟩
  unfold idealHit saving score2
  unfold score2 at h
  linarith only [hs, mul_le_mul_of_nonneg_left h hk]

end MapEquation.Hier
