import MapEquation.Grid

/-! Two-dimensional variance bound and rounding of the four directed tests. -/
noncomputable section
namespace MapEquation.Grid
open Real Finset
set_option linter.unusedSectionVars false
variable {X D S : Type*} [Fintype X] [Nonempty X] [Fintype D] [Nonempty D]

def mean (g : X → X → D → ℝ) := av (line g)
def mom (r : X → ℝ) := av fun i => (r i)^2
def dot (r t : X → ℝ) := av fun i => r i * t i

theorem symm_mean (g : X → X → D → ℝ) : mean (flip g) = mean g :=
  (interchange g).symm

theorem mean_add (g k : X → X → D → ℝ) :
    mean (fun x y z => g x y z + k x y z) = mean g + mean k := by
  unfold mean line
  simp only [av_add]

theorem proj (g : X → X → D → ℝ) :
    mean (fun i j k => 2*(line g i * g i j k) - (line g i)^2) = mom (line g) := by
  unfold mean mom
  congr 1
  funext i
  change av (fun j => av fun k => 2*(line g i * g i j k) - (line g i)^2) = _
  simp only [av_sub, scale, const]
  unfold line
  ring

theorem anova (g : X → X → D → ℝ) (hg : ∀ i j k, 0 ≤ g i j k ∧ g i j k ≤ 1) :
    mom (line g) + mom (line (flip g)) ≤ mean g + (mean g)^2 := by
  let p := mean g
  let r := line g
  let y := line (flip g)
  let a := fun i j k => 2*(r i * g i j k) - (r i)^2
  let b := fun i j k => 2*(y j * g i j k) - (y j)^2
  have ea : mean a = mom r := proj g
  have eb : mean b = mom y := (symm_mean b).symm.trans (proj (flip g))
  have hh : mean (fun i j k => a i j k + b i j k) ≤
      mean (fun i j k => g i j k + 2*(r i * y j) +
        2*p*(g i j k - r i - y j) + p^2) := by
    apply mono; apply line_mono
    intro i j k
    dsimp only [a,b]
    nlinarith [(hg i j k).1, (hg i j k).2, sq_nonneg (g i j k - r i - y j + p)]
  rw [mean_add, ea, eb] at hh
  have cross : av (fun i => r i * p) = p * av r := by
    simp_rw [mul_comm _ p, scale]
  have er : av r = p := rfl
  have ey : av y = p := symm_mean g
  unfold mean line at hh
  simp only [av_add, av_sub, scale, const, cross, er, ey] at hh
  change mom r + mom y ≤ p + p^2
  change mom r + mom y ≤ p + 2*(p*p) + 2*p*(p-p-p) + p^2 at hh
  linarith

def comp (T : X → X → D → ℝ) := fun j i k => 1 - T i j k

theorem line_comp (T : X → X → D → ℝ) (j : X) :
    line (comp T) j = 1 - line (flip T) j := by
  unfold line comp flip
  simp only [av_sub, const]

structure Profile (r c : X → ℝ) (p : ℝ) : Prop where
  row : av r = p
  col : av c = 1-p
  unit : 0 ≤ p ∧ p ≤ 1
  energy : mom r + mom c ≤ 1 - p*(1-p)

theorem profile (T : X → X → D → ℝ) (hT : ∀ i j k, 0 ≤ T i j k ∧ T i j k ≤ 1) :
    Profile (line T) (line (comp T)) (mean T) := by
  have hf : av (line (flip T)) = mean T := symm_mean T
  refine ⟨rfl, ?_, ⟨nonneg (line_nn fun i j k => (hT i j k).1), ?_⟩, ?_⟩
  · unfold av at hf ⊢
    simp_rw [line_comp, sum_sub_distrib, sub_div, hf]
    exact congrArg (· - mean T) (const (X := X) 1)
  · have h := mono (line_mono (g := fun _ _ _ => 1) fun i j k => (hT i j k).2)
    unfold line at h
    simpa only [const] using h
  · have hh : mom (line (comp T)) = 1 - 2*mean T + mom (line (flip T)) := by
      unfold mom
      simp_rw [line_comp, show ∀ x : ℝ, (1-x)^2 = 1-2*x+x^2 from fun x => by ring]
      rw [av_add, av_sub, scale, const, hf]
    linarith [anova T hT]

theorem pair_dot (r t : X → ℝ) :
    2 * dot r t + (av r - av t)^2 ≤ mom r + mom t := by
  let d := av r - av t
  have h : av (fun i => 2*(r i*t i) + 2*d*(r i-t i) - d^2) ≤
      av (fun i => (r i)^2 + (t i)^2) := by
    apply mono
    intro i
    nlinarith [sq_nonneg (r i-t i-d)]
  rw [av_sub, av_add, scale, scale, av_sub, const, av_add] at h
  unfold dot mom
  unfold d at h
  linarith

def sat (b : Bool) (p t : ℝ) := if b then p*(1-t)+(1-p)*t else p*t+(1-p)*(1-t)
def varB (p : ℝ) := p*(1-p)
def pairBound (b : Bool) (p t : ℝ) := sat b p t + (varB p + varB t)/2

theorem pair_dot_bound {r c u v : X → ℝ} {p t : ℝ}
    (g : Profile r c p) (k : Profile u v t) (b : Bool) :
    (if b then dot r v + dot c u else dot r u + dot c v) ≤ pairBound b p t := by
  have h1 := pair_dot r u
  have h2 := pair_dot c v
  have h3 := pair_dot r v
  have h4 := pair_dot c u
  cases b <;> simp only [pairBound, sat, varB, g.row, g.col, k.row, k.col,
    Bool.false_eq_true, if_false, if_true] at * <;> linarith [g.energy, k.energy]

def midpoint (x y : ℝ) := (x+y)/2

/-- Each edge pays for the two average self tests at its ends.
The two orientations on the cross tests are both essential here. -/
theorem four_tests (b : Bool) (x y z w : ℝ) :
    pairBound false x y + pairBound false z w + pairBound b x w + pairBound b z y ≤
      2 * (1 + sat b (midpoint x y) (midpoint z w)) := by
  cases b <;> simp [pairBound, sat, varB, midpoint] <;>
    nlinarith [sq_nonneg (x-y+z-w), sq_nonneg (x-y-z+w), sq_nonneg (x-y), sq_nonneg (z-w)]

end MapEquation.Grid
