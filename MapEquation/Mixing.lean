module

public import MapEquation.Relative

/-! Perturbing line tests without paying a factor for the number of modules. -/
@[expose] public noncomputable section
namespace MapEquation.Grid
open Real Finset
set_option linter.unusedSectionVars false
variable {X S : Type*} [Fintype X] [Nonempty X] [Fintype S]

def Kernel (X : Type*) := (X → ℝ) → (X → ℝ)

instance : CoeFun (Kernel X) (fun _ => (X → ℝ) → (X → ℝ)) := ⟨id⟩

def Subprob (g : S → X → ℝ) := (∀ s i, 0 ≤ g s i) ∧ (∀ i, ∑ s, g s i ≤ 1)

def act (K : Kernel X) (g : S → X → ℝ) := fun s => K (g s)

def pay (w : S → ℝ) (g h : S → X → ℝ) := ∑ s, w s * dot (g s) (h s)

theorem energy_le {g : S → X → ℝ} (hg : Subprob g) : ∑ s, mom (g s) ≤ 1 := by
  unfold mom
  rw [sum_av]
  apply le_trans _ (const (X := X) 1).le
  apply mono
  intro i
  apply le_trans _ (hg.2 i)
  apply sum_le_sum
  intro s hs
  have hu := (single_le_sum (fun t _ => hg.1 t i) hs).trans (hg.2 i)
  nlinarith [hg.1 s i]

/-- A squared operator norm estimate suffices, including for non-symmetric kernels. -/
theorem spectral_pair {f g u v : X → ℝ} {δ : ℝ} (hd : 0 < δ)
    (h : mom (fun i => u i - v i) ≤ δ^2 * mom g) :
    |dot f u - dot f v| ≤ δ/2 * (mom f + mom g) := by
  have upper : av (fun i => 2*δ*(f i*u i - f i*v i)) ≤
      av (fun i => δ^2*(f i)^2 + (u i-v i)^2) := by
    apply mono; intro i; nlinarith [sq_nonneg (δ*f i - (u i-v i))]
  have lower : av (fun i => 2*δ*(f i*v i - f i*u i)) ≤
      av (fun i => δ^2*(f i)^2 + (u i-v i)^2) := by
    apply mono; intro i; nlinarith [sq_nonneg (δ*f i + (u i-v i))]
  rw [scale, av_sub, av_add, scale] at upper lower
  unfold dot mom at *
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hd
    linarith only [lower,h]
  · apply le_of_mul_le_mul_left _ hd
    linarith only [upper,h]

def Near (S : Type*) [Fintype S] (K J : Kernel X) (δ : ℝ) :=
  ∀ (w : S → ℝ) (g h : S → X → ℝ), (∀ s, 0 ≤ w s ∧ w s ≤ 1) →
    Subprob g → Subprob h → |pay w g (act K h) - pay w g (act J h)| ≤ δ

theorem spectral_near (S : Type*) [Fintype S] {K J : Kernel X} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ g, mom (fun i => K g i - J g i) ≤ δ^2 * mom g) : Near S K J δ := by
  intro w f g hw hf hg
  unfold pay act
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have each (s : S) : |w s * dot (f s) (K (g s)) - w s * dot (f s) (J (g s))| ≤
      δ/2 * (mom (f s) + mom (g s)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw s).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw s).2).trans (spectral_pair hd (h (g s)))
  apply (sum_le_sum fun s _ => each s).trans
  rw [← mul_sum, sum_add_distrib]
  nlinarith [energy_le hf, energy_le hg]

def chain (K J : Kernel X) : Kernel X := fun g => K (J g)

structure Walk (S : Type*) [Fintype S] (K : Kernel X) : Prop where
  preserves : ∀ g : S → X → ℝ, Subprob g → Subprob (act K g)
  reversible : ∀ (w : S → ℝ) (g h : S → X → ℝ), pay w g (act K h) = pay w (act K g) h

theorem triangle {a b c d e : ℝ} (h : |a-b| ≤ d) (k : |b-c| ≤ e) : |a-c| ≤ d+e := by
  rw [abs_le] at *
  constructor <;> linarith [h.1,h.2,k.1,k.2]

/-- B is either the identity or the involution moving to the other incidence.
Only the ideal averaging and B must be reversible. -/
theorem sandwich {K J B : Kernel X} {δ : ℝ} (h : Near S K J δ)
    (hk : ∀ g : S → X → ℝ, Subprob g → Subprob (act K g))
    (hj : Walk S J) (hb : Walk S B) :
    Near S (chain K (chain B K)) (chain J (chain B J)) (δ+δ) := by
  intro w g f hw hg hf
  have single := h w g _ hw hg (hb.preserves _ (hk _ hf))
  have other := h w _ f hw (hb.preserves _ (hj.preserves _ hg)) hf
  rw [← hb.reversible, ← hb.reversible, ← hj.reversible, ← hj.reversible] at other
  exact triangle single other

end MapEquation.Grid
