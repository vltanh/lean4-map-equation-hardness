module

public import MapEquation

@[expose] public noncomputable section
open Finset Real
namespace MapEquation
variable {ι : Type*} (P : Finset ι)

namespace Hier
open Grid
section
variable {U T P : Type*} [Fintype U] [DecidableEq U] [Fintype P]
  [Fintype T] [DecidableEq T]

variable [Nonempty U] [Nonempty P]

/-- Expansion of the actual codebook entropy and its upper bound without expansion. -/
theorem entropyIdentity (G : Regular U P) (B : Tree U T) {σ : T → T} (hσ : Parents B σ) :
    codebooks G B σ = mapCost G B ∧
    codebooks G B σ ≤ structural G B + log 2 + 2*log 2 * ∑ v, exitOf G B v := by
  rw [codebooks_eq G B hσ]
  exact ⟨rfl, exit_bound G B⟩

/-- Expansion controls the full cost independently of depth. -/
theorem entropyFloor (G : Regular U P) (B : Tree U T) {σ : T → T} (hσ : Parents B σ)
    {γ : ℝ} (hg : 0 < γ) (hu : γ ≤ 1) (hx : Expands G γ) :
    structural G B + log γ - 1 ≤ codebooks G B σ := by
  rw [codebooks_eq G B hσ]
  exact structural_lower G B hg hu hx

/-- Comparison using only the average number of books on a vertex path. -/
theorem meanDepthBound (G : Regular U P) (B : Tree U T) {σ : T → T} (hσ : Parents B σ)
    {h : ℝ} (bound : av (fun x => ((univ.filter fun v => x ∈ B.block v).card : ℝ)) ≤ h) :
    structural G B - log h ≤ codebooks G B σ ∧
    codebooks G B σ ≤ structural G B + 2 * log 2 * (h-1) := by
  rw [codebooks_eq G B hσ]
  exact depth_compare G B ((mean_depth B).le.trans bound)


end
section
variable {X I D V E P T : Type} [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype I] [Nonempty I] [DecidableEq I] [Fintype D] [Nonempty D]
  [Fintype V] [Fintype E] [Nonempty E] [Fintype P] [Nonempty P]
  [Fintype T] [DecidableEq T]
local notation "U" => X × X × I


variable {G : Regular (X × X × I) P} {edges : E → Edge V} {L R : V → D → I} {π : I → V}
  {ε : ℝ} (M : GridInstance G edges L R π ε)
include M

/-- Encoding and decoding at arbitrary scores. One assignment controls both lower bounds. -/
theorem gridBounds (B : Tree U T) {σ : T → T} (hσ : Parents B σ) :
    (∀ p, integral p → ∀ y, y ≤ 1 → y ≤ score2 edges p →
      Grid.code G (honest π p) ≤ (coeff y + ε/2)*log (Grid.size U)) ∧
    ∃ p, integral p ∧
      (coeff (score2 edges p) - ε/2)*log (Grid.size U) ≤ structural G B ∧
      (coeff (score2 edges p) - ε/2)*log (Grid.size U) ≤ codebooks G B σ := by
  exact ⟨fun _ hp _ hy hs => M.encode hp hy hs, M.decode B hσ⟩

/-- An output competitive with all coordinate partitions decides the binary promise. -/
theorem gridTest {y z r : ℝ} (hy : y ≤ 1) (hr : 0 ≤ r)
    (margin : r * (coeff y + ε/2) < coeff z - ε/2) (hU : 1 < Grid.size U)
    (promise : (∃ p, integral p ∧ y ≤ score2 edges p) ∨
      (∀ p, integral p → score2 edges p ≤ z))
    (B : Tree U T) {σ : T → T} (hσ : Parents B σ)
    (approx : ∀ p, integral p → codebooks G B σ ≤ r * Grid.code G (honest π p)) :
    (∃ p, integral p ∧ y ≤ score2 edges p) ↔
      codebooks G B σ ≤ r * ((coeff y + ε/2)*log (Grid.size U)) := by
  exact M.binary_test hy hr margin hU promise B hσ approx

variable [Nontrivial X]
/-- Test after degree reduction given a projection and comparison with lifted flat costs. -/
theorem liftTest {W J Q : Type} [Fintype W] [Nonempty W] [DecidableEq W]
    [Fintype J] [DecidableEq J] [Fintype Q] [Nonempty Q]
    (F : Regular W Q) (B : Tree W J) {σ : J → J} (hσ : Parents B σ)
    (projected : Tree U T) {α k Γ r : ℝ} (hα : 0 < α) (hk : 0 < k)
    (hg : 0 < Γ) (hu : Γ ≤ 1) (hx : Expands F Γ)
    (projection : α * structural G projected ≤ structural F B)
    (hr : 1 ≤ r) (slack : ε ≤ (101 - 100*r) / (256*(1+r)))
    (overhead : r*(log k + f (1+α) - f α) + 1 - log Γ <
      α * ((101-100*r)/256) * log (Grid.size U))
    (promise : (∃ p, integral p ∧ 3/4 - 4*ε ≤ score2 edges p) ∨
      (∀ p, integral p → score2 edges p ≤ 11/16 + 4*ε))
    (approx : ∀ p, integral p → codebooks F B σ ≤
      r * (α * Grid.code G (honest π p) + log k + f (1+α) - f α)) :
    (∃ p, integral p ∧ 3/4 - 4*ε ≤ score2 edges p) ↔
    codebooks F B σ ≤ r * (α * ((100/128+ε)*log (Grid.size U)) + log k + f (1+α) - f α) := by
  apply M.distinguish_lift F B hσ projected hα hk hg hu hx projection hr slack overhead promise
  intro p hp τ hτ
  rw [codebooks_eq _ _ hτ, flat_cost, Ports.lift_identity hα hk (Grid.size_pos _)]
  exact approx p hp

end
end Hier

namespace Walk
open scoped Classical
variable {V : Type} [Fintype V]

variable (G : Chain V)
/-- A reference set of conductance at most p forces a small sweep set within the dyadic horizon. -/
theorem sweepCut (s : Finset V) (hs : s.Nonempty) {p k : ℝ}
    (h : 0 < p) (hp : p ≤ 1) (hk : 0 < k) (size : s.card ≤ k)
    (small : boundary G s ≤ p*s.card) (j : ℕ)
    (time : log k ≤ ((2^j:ℕ):ℝ)*p) (time' : ((2^j:ℕ):ℝ)*p ≤ 2*log k) :
    ∃ x ∈ s, ∃ t < 2^j, ∃ u : ℝ, 0 ≤ u ∧
      let S := upper ((lazyStep G)^[t] (point x)) u
      S.Nonempty ∧ (S.card:ℝ) ≤ 4*k^5 ∧ boundary G S ≤ 7*√p*S.card := by
  exact walk_cut G s hs h hp hk size small j time time'

end Walk

namespace Refinement
open Grid Hier Walk
open scoped Classical
variable {U P : Type} [Fintype U] [Nonempty U] [DecidableEq U] [Fintype P] [Nonempty P]
variable (L : ℕ → U → U) (m : ℕ) (G : Regular U P)

/-- Arbitrary capped labelings yield a pure hierarchy with controlled depth and entropy. -/
theorem pureCode (root : Fintype.card U ≤ limit m) (cap : Cap L m (fun k => 4*k^5)) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (B : Tree U T) (σ : T → T),
      Parents B σ ∧ (∀ x y, y ∈ B.block (B.join x x) → B.join x x = B.join y y) ∧
      (∀ x, (univ.filter fun v => x ∈ B.block v).card ≤ m+1) ∧
      codebooks G B σ ≤ 1 + 8*log 2 + 12*log 2*total m (fun i => av (split L G i)) := by
  obtain ⟨σ,hσ⟩ := parents_exist (tree L m)
  refine ⟨Book L m, inferInstance, inferInstance, tree L m, σ, hσ,
    pure_books L m, depth L m, ?_⟩
  rw [codebooks_eq G _ hσ]
  exact output G (tree L m) m (split L G) (split_nn L G)
    (walk_last L m G cap root) (exit_sum L m G)

end Refinement
namespace Refinement
open Grid Hier Walk
open scoped Classical
variable {U P I T : Type} [Fintype U] [Nonempty U] [DecidableEq U]
  [Fintype P] [Nonempty P] [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
variable (G : Regular U P) (L : ℕ → U → U) (m : ℕ)

/-- Given a numerical certificate and a history of sweep comparisons, the same
pure tree attains both upper bounds. The reference entropy includes all vertex symbols. -/
theorem walkCertificate (R : Transport.Certificate (U × P) I) (D : History G L m R)
    (A : Tree U T) {τ : T → T} (hτ : Parents A τ)
    (cost : av R.cost = codebooks G A τ) (degrees : ∀ e, R.degree e = Grid.size P) :
    max (max (log 2) (log (Grid.size P))) (score G L m / 84672) ≤ codebooks G A τ ∧
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (B : Tree U J) (σ : J → J),
      Parents B σ ∧ (∀ x y, y ∈ B.block (B.join x x) → B.join x x = B.join y y) ∧
      (∀ x, (univ.filter fun v => x ∈ B.block v).card ≤ m+1) ∧
      codebooks G B σ ≤ 1 + 8*log 2 + 12*log 2*total m (rateAt G L) ∧
      codebooks G B σ ≤ 7 + 3500*√((log (Grid.size U)/log 2)*codebooks G A τ) := by
  rw [codebooks_eq G A hτ] at cost ⊢
  obtain ⟨lower, σ, hσ, bounds⟩ := walk_code G L m R D A cost degrees
  exact ⟨lower, Book L m, inferInstance, inferInstance, tree L m, σ, hσ,
    pure_books L m, depth L m, bounds⟩

end Refinement

section
variable {U J I : Type} [Fintype U] [Fintype J] [Nonempty U] [Nonempty J]

variable {G : Atoms U} {a : ℝ} {cut : ModuleSet U J → ℝ}
/-- A partition costs at most the benchmark exactly when all its modules are
canonical. Under `PackingBound G δ`, every partition costs at least
`0.0003 * δ` nats above the benchmark. -/
theorem blockGap (t : Tune a (target a (Grid.size U))) (B : Blocks G a cut) :
    (Factor G ↔ HasCode a cut (refCost U J a)) ∧
    ∀ (P : Finset I) (M : I → ModuleSet U J), Partition P M →
      (code a cut P M ≤ refCost U J a ↔ ∀ i ∈ P, canonical G (M i)) ∧
      ∀ δ, PackingBound G δ → refCost U J a + 0.0003*δ ≤ code a cut P M := by
  exact ⟨(reduction t B).1, fun _ _ p =>
    ⟨optimum_iff t B p, fun _ h => soundness t B h p⟩⟩

/-- A single test tolerating both additive and relative error on a prepared instance. -/
theorem blockTest (t : Tune a (target a (Grid.size U))) (B : Blocks G a cut)
    {δ ε b : ℝ} (he : 0 ≤ ε)
    (margin : ε * (log (Fintype.card J) + 3.2654) + b < 0.0003 * δ)
    (promise : Factor G ∨ PackingBound G δ)
    {P : Finset I} {M : I → ModuleSet U J} (p : Partition P M)
    (approx : ∀ K, HasCode a cut K → code a cut P M ≤ (1+ε)*K+b) :
    Factor G ↔ code a cut P M ≤ (1+ε)*refCost U J a+b := by
  exact (reduction t B).distinguish t he margin promise p approx

end
end MapEquation
