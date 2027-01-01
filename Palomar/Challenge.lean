module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.Prod

/-!
# Finite bounds for the map equation

Costs include the stationary entropy, in nats. A step chooses a uniform vertex
and a uniform incident edge in a finite simple regular graph. The comparison
allows mixed books and arbitrary finite depth. A grid with measured discrepancy
transfers binary promises to the cost of any returned tree. The separate block
test concerns only flat partitions. The sweep theorem allows any symmetric
stochastic matrix. The refinement theorem constructs books from capped cuts.

The source promises, the graph constructions and running times belong to the
manuscript. Each implication below lists the finite data it needs.
-/

@[expose] public noncomputable section
open Finset Real
namespace MapEquation

/-- Entropy primitive with value zero at zero. -/
def f (x : ℝ) := x * log x
variable {ι : Type*} (P : Finset ι)
/-- Flat cost for vertex entropy H, module masses p and outgoing flows c. -/
def expanded (H : ℝ) (p c : ι → ℝ) :=
  H + f (∑ i ∈ P, c i) + ∑ i ∈ P, (f (p i + c i) - 2 * f (c i))

namespace Grid
variable {U P S I X V E D : Type*} [Fintype U] [Fintype P] [Fintype S] [DecidableEq S]
  [Fintype X] [Fintype I] [Fintype D] [Fintype E]
open scoped Classical

/-- Cardinality as a real number. -/
def size (X : Type*) [Fintype X] : ℝ := Fintype.card X
/-- Uniform mean. -/
def av (g : X → ℝ) : ℝ := (∑ i, g i) / size X
/-- Average over a row and the auxiliary indices D. -/
def line (g : X → X → D → ℝ) (i : X) := av fun j => av (g i j)
/-- Transpose the coordinates. -/
def flip (g : X → X → D → S) (j i : X) := g i j
/-- Indicator of a label at a grid position. -/
def mass (g : X → X → D → S) (s : S) (i j : X) (k : D) : ℝ :=
  if g i j k = s then 1 else 0
/-- Row frequency of a label. -/
def freq (g : X → X → D → S) (i : X) (s : S) := line (mass g s) i
/-- Probability of satisfying equality (false) or inequality (true) for independent bits. -/
def sat (b : Bool) (p t : ℝ) := if b then p*(1-t)+(1-p)*t else p*t+(1-p)*(1-t)
/-- A labeling of a square grid with auxiliary indices. -/
abbrev Board (X D S : Type*) := X → X → D → S
/-- Select rows or columns. -/
def axis (g : Board X D S) (b : Bool) := if b then flip g else g
/-- Agreement on a random line, weighted by the information of the shared label. -/
def test (μ : S → ℝ) (g k : Board X D S) (a b : Bool) :=
  av fun i => ∑ s, -log (μ s) * (freq (axis g a) i s * freq (axis k b) i s)
/-- Sum the complementary axis choices for a given sign. -/
def paired (μ : S → ℝ) (g k : Board X D S) (b : Bool) :=
  test μ g k false b + test μ g k true (!b)
/-- A binary constraint between distinct variables. -/
structure Edge (V : Type*) where
  u : V
  v : V
  diff : u ≠ v
  sign : Bool
/-- Satisfaction probability for one constraint. -/
def value (p : V → ℝ) (e : Edge V) := sat e.sign (p e.u) (p e.v)
/-- Average over self tests, cross tests and complementary axes. -/
def benefit (μ : S → ℝ) (L R : V → Board X D S) (e : Edge V) :=
  (paired μ (L e.u) (R e.u) false + paired μ (L e.v) (R e.v) false +
   paired μ (L e.u) (R e.v) e.sign + paired μ (L e.v) (R e.u) e.sign) / 8
/-- Mean satisfied fraction on Boolean assignments. -/
def score2 (edges : E → Edge V) (p : V → ℝ) := av fun e => value p (edges e)
/-- Mean ideal saving over the constraint list. -/
def saving (edges : E → Edge V) (μ : S → ℝ) (L R : V → Board X D S) :=
  av fun e => benefit μ L R (edges e)
/-- Boolean assignment written in real coordinates. -/
def integral (p : V → ℝ) := ∀ v, p v = 0 ∨ p v = 1
/-- Stationary mass of a vertex in a regular graph. -/
def uniform (X : Type*) [Fintype X] (_ : X) := (size X)⁻¹
/-- Flat cost in terms of visit masses and conditional exit probabilities. -/
def length (H : ℝ) (μ r : S → ℝ) := expanded univ H μ (fun s => μ s * r s)
/-- Limiting normalized length at satisfaction fraction x. -/
def coeff (x : ℝ) := (7-x)/8
/-- A simple undirected graph with neighbors indexed by P. -/
structure Regular (U P : Type*) where
  nbr : U → P → U
  distinct : ∀ x, Function.Injective (nbr x)
  loopless : ∀ x i, nbr x i ≠ x
  symm : ∀ x i, ∃ j, nbr (nbr x i) j = x
/-- Probability of starting in class s. -/
def visits (c : U → S) (s : S) := av fun x => if c x = s then (1:ℝ) else 0
/-- Probability of staying inside s. -/
def inside (G : Regular U P) (c : U → S) (s : S) :=
  av fun x => av fun i => if c x = s ∧ c (G.nbr x i) = s then (1:ℝ) else 0
/-- Exit probability conditional on starting in s. -/
def rate (G : Regular U P) (c : U → S) (s : S) := 1 - inside G c s / visits c s
/-- Full flat description length. -/
def code (G : Regular U P) (c : U → S) :=
  length (log (size U)) (visits c) (rate G c)
/-- Restrict a labeling to the auxiliary indices assigned to a variable. -/
def boardOf (c : X × X × I → S) (d : V → D → I) (v : V) : Board X D S :=
  fun i j k => c (i,j,d v k)
/-- Read the coordinate selected by the variable of the given index. -/
def honest (π : I → V) (p : V → ℝ) (x : X × X × I) :=
  if p (π x.2.2) = 1 then x.1 else x.2.1

end Grid

namespace Hier
open Grid
section
variable {U T P S : Type*} [Fintype U] [DecidableEq U] [Fintype P]
  [Fintype T] [DecidableEq T]

/-- Contribution of a book of exit rate e and separation probability d. -/
def charge (e d : ℝ) := f (2*e+d) - 2*f e
/-- Distinct nonempty laminar sets with a least common book for each pair of vertices. -/
structure Tree (U T : Type*) where
  block : T → Finset U
  nonempty : ∀ v, (block v).Nonempty
  inj : Function.Injective block
  nested : ∀ v w x, x ∈ block v → x ∈ block w → block v ⊆ block w ∨ block w ⊆ block v
  join : U → U → T
  left : ∀ x y, x ∈ block (join x y)
  right : ∀ x y, y ∈ block (join x y)
  least : ∀ x y v, x ∈ block v → y ∈ block v → block (join x y) ⊆ block v
/-- Stationary mass of a set. -/
def volume (A : Finset U) : ℝ := (A.card : ℝ) / size U
/-- Stationary probability of leaving a set in one step. -/
def flow (G : Regular U P) (A : Finset U) :=
  av fun z : U × P => if z.1 ∈ A ∧ G.nbr z.1 z.2 ∉ A then (1:ℝ) else 0
/-- Lower bound on every cut flow in terms of the masses of its sides. -/
def Expands (G : Regular U P) (γ : ℝ) :=
  ∀ A : Finset U, γ * volume A * (1-volume A) ≤ flow G A
/-- Visit mass of a book. -/
def massOf (B : Tree U T) (v : T) := volume (B.block v)
/-- Exit rate of a book. -/
def exitOf (G : Regular U P) (B : Tree U T) (v : T) := flow G (B.block v)
/-- Lowest common book of the endpoints of a step. -/
def atBook (G : Regular U P) (B : Tree U T) (z : U × P) := B.join z.1 (G.nbr z.1 z.2)
/-- Probability that a step has lowest common book v. -/
def splitMass (G : Regular U P) (B : Tree U T) (v : T) :=
  av fun z => if atBook G B z = v then (1:ℝ) else 0
/-- Hierarchical cost expressed through separation and exit probabilities. -/
def mapCost (G : Regular U P) (B : Tree U T) :=
  log (size U) + ∑ v, charge (exitOf G B v) (splitMass G B v)
/-- Mean logarithm of the size of the lowest common book. -/
def structural (G : Regular U P) (B : Tree U T) :=
  log (size U) + av fun z => log (massOf B (atBook G B z))
/-- Each nonroot book maps to its least strict ancestor. -/
def Parents (B : Tree U T) (π : T → T) :=
  ∀ u v, B.block u ⊂ B.block v →
    B.block u ⊂ B.block (π u) ∧ B.block (π u) ⊆ B.block v
/-- Sum of weights of symbols assigned to a book. -/
def tokens {A : Type*} [Fintype A] (p : A → T) (w : A → ℝ) (v : T) :=
  ∑ i, if p i = v then w i else 0
/-- Book that directly names a vertex. -/
def leaves (B : Tree U T) (x : U) := B.join x x
/-- Total rate of exit, child and vertex symbols. -/
def useRate (G : Regular U P) (B : Tree U T) (π : T → T) (v : T) :=
  exitOf G B v + (tokens π (exitOf G B) v + tokens (leaves B) (uniform U) v)
/-- Sum of use rates times the entropy of each book's symbol distribution. -/
def codebooks (G : Regular U P) (B : Tree U T) (π : T → T) :=
  ∑ v, (f (useRate G B π v) - f (exitOf G B v) -
      tokens π (fun u => f (exitOf G B u)) v -
      tokens (leaves B) (fun x => f (uniform U x)) v)
variable [Nonempty U] [Nonempty P]

/-- Expansion of the actual codebook entropy and its upper bound without expansion. -/
theorem entropyIdentity (G : Regular U P) (B : Tree U T) {σ : T → T} (hσ : Parents B σ) :
    codebooks G B σ = mapCost G B ∧
    codebooks G B σ ≤ structural G B + log 2 + 2*log 2 * ∑ v, exitOf G B v := by
  sorry

/-- Expansion controls the full cost independently of depth. -/
theorem entropyFloor (G : Regular U P) (B : Tree U T) {σ : T → T} (hσ : Parents B σ)
    {γ : ℝ} (hg : 0 < γ) (hu : γ ≤ 1) (hx : Expands G γ) :
    structural G B + log γ - 1 ≤ codebooks G B σ := by
  sorry

/-- Comparison using only the average number of books on a vertex path. -/
theorem meanDepthBound (G : Regular U P) (B : Tree U T) {σ : T → T} (hσ : Parents B σ)
    {h : ℝ} (bound : av (fun x => ((univ.filter fun v => x ∈ B.block v).card : ℝ)) ≤ h) :
    structural G B - log h ≤ codebooks G B σ ∧
    codebooks G B σ ≤ structural G B + 2 * log 2 * (h-1) := by
  sorry

/-- Probability that a step stays in one label class. -/
def collision [DecidableEq S] (G : Regular U P) (c : U → S) :=
  av fun z : U × P => if c z.1 = c (G.nbr z.1 z.2) then (1:ℝ) else 0
/-- Loss from the coarse and fine mass cuts. -/
def error (H a θ δ : ℝ) := (θ + θ^2 + 3*δ/2)*H - log a

end
section
variable {X I D V E P T : Type} [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype I] [Nonempty I] [DecidableEq I] [Fintype D] [Nonempty D]
  [Fintype V] [Fintype E] [Nonempty E] [Fintype P] [Nonempty P]
  [Fintype T] [DecidableEq T]
local notation "U" => X × X × I

section
variable {X D S V E : Type*} [Fintype X] [Fintype D] [Fintype S] [DecidableEq S] [Fintype E]
/-- A weight with negative logarithm one. -/
def unitWeight (S : Type*) (_ : S) := Real.exp (-1)
/-- Probability that the ideal grid test sees equal labels. -/
def idealHit (edges : E → Edge V) (L R : V → Board X D S) :=
  saving edges (unitWeight S) L R
end
/-- A grid with incidence maps, uniform collision discrepancy, expansion and finite error budgets. -/
structure GridInstance (G : Regular U P) (edges : E → Edge V)
    (L R : V → D → I) (π : I → V) (ε : ℝ) where
  left : ∀ v k, π (L v k) = v
  right : ∀ v k, π (R v k) = v
  a : ℝ
  θ : ℝ
  δ : ℝ
  γ : ℝ
  fineSize : 1 / size U ≤ a / size X
  upper : a ≤ 1
  positive : 0 ≤ θ
  coarseSize : size I * a ≤ θ^2
  slack : 0 ≤ δ
  mixing : ∀ (S : Type) [Fintype S] [DecidableEq S] (c : U → S),
    |collision G c - idealHit edges (boardOf c L) (boardOf c R)| ≤ δ
  gap : 0 < γ
  unit : γ ≤ 1
  expands : Expands G γ
  yesError : log (size I) + log (size X) * δ + 4 ≤ ε / 2 * log (size U)
  noError : error (log (size U)) a θ δ - log γ + 1 ≤ ε / 2 * log (size U)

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
  sorry

/-- An output competitive with all coordinate partitions decides the binary promise. -/
theorem gridTest {y z r : ℝ} (hy : y ≤ 1) (hr : 0 ≤ r)
    (margin : r * (coeff y + ε/2) < coeff z - ε/2) (hU : 1 < Grid.size U)
    (promise : (∃ p, integral p ∧ y ≤ score2 edges p) ∨
      (∀ p, integral p → score2 edges p ≤ z))
    (B : Tree U T) {σ : T → T} (hσ : Parents B σ)
    (approx : ∀ p, integral p → codebooks G B σ ≤ r * Grid.code G (honest π p)) :
    (∃ p, integral p ∧ y ≤ score2 edges p) ↔
      codebooks G B σ ≤ r * ((coeff y + ε/2)*log (Grid.size U)) := by
  sorry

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
  sorry

end
end Hier

namespace Walk
open scoped Classical
variable {V : Type} [Fintype V]

/-- Symmetric stochastic transition matrix on V. -/
structure Chain (V : Type) [Fintype V] where
  a : V → V → ℝ
  pos : ∀ i j, 0 ≤ a i j
  sym : ∀ i j, a i j = a j i
  row : ∀ i, ∑ j, a i j = 1
/-- Indicator of a set. -/
def mark (s : Finset V) (i : V) : ℝ := if i ∈ s then 1 else 0
/-- Unit mass at a starting state. -/
def point (x i : V) : ℝ := if i = x then 1 else 0
variable (G : Chain V)
/-- Application of the transition matrix. -/
def step (f : V → ℝ) (i : V) := ∑ j, G.a i j * f j
/-- Stay with probability one half and otherwise apply the transition. -/
def lazyStep (f : V → ℝ) (i : V) := (f i + step G f i)/2
/-- Total outgoing transition mass. -/
def boundary (s : Finset V) := ∑ i ∈ s, ∑ j, G.a i j * (1 - mark s j)
/-- Strict upper level set. -/
def upper (z : V → ℝ) (t : ℝ) := univ.filter (fun i => t < z i)
/-- A reference set of conductance at most p forces a small sweep set within the dyadic horizon. -/
theorem sweepCut (s : Finset V) (hs : s.Nonempty) {p k : ℝ}
    (h : 0 < p) (hp : p ≤ 1) (hk : 0 < k) (size : s.card ≤ k)
    (small : boundary G s ≤ p*s.card) (j : ℕ)
    (time : log k ≤ ((2^j:ℕ):ℝ)*p) (time' : ((2^j:ℕ):ℝ)*p ≤ 2*log k) :
    ∃ x ∈ s, ∃ t < 2^j, ∃ u : ℝ, 0 ≤ u ∧
      let S := upper ((lazyStep G)^[t] (point x)) u
      S.Nonempty ∧ (S.card:ℝ) ≤ 4*k^5 ∧ boundary G S ≤ 7*√p*S.card := by
  sorry

/-- Sum over scales with dyadic weights. -/
def total (m : ℕ) (c : ℕ → ℝ) := ∑ i ∈ range m, (2:ℝ)^i*c i
end Walk

namespace Refinement
open Grid Hier Walk
open scoped Classical
variable {U P : Type} [Fintype U] [Nonempty U] [DecidableEq U] [Fintype P] [Nonempty P]
variable (L : ℕ → U → U) (m : ℕ) (G : Regular U P)

/-- Indicator of endpoints separated at scale i. -/
def split (i : ℕ) (e : U × P) : ℝ :=
  if L i e.1 = L i (G.nbr e.1 e.2) then 0 else 1
/-- Doubly exponential size limit at scale i. -/
def limit (i : ℕ) : ℕ := 2^(2^i:ℕ)
/-- Each label class obeys the enlarged size limit. -/
def Cap (enlarge : ℕ → ℕ) :=
  ∀ i < m, ∀ x, (univ.filter fun y => L i x = L i y).card ≤ enlarge (limit i)
/-- Arbitrary capped labelings yield a pure hierarchy with controlled depth and entropy. -/
theorem pureCode (root : Fintype.card U ≤ limit m) (cap : Cap L m (fun k => 4*k^5)) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (B : Tree U T) (σ : T → T),
      Parents B σ ∧ (∀ x y, y ∈ B.block (B.join x x) → B.join x x = B.join y y) ∧
      (∀ x, (univ.filter fun v => x ∈ B.block v).card ≤ m+1) ∧
      codebooks G B σ ≤ 1 + 8*log 2 + 12*log 2*total m (fun i => av (split L G i)) := by
  sorry

end Refinement

namespace Transport
open Grid
variable {E I : Type*} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]
/-- Rate counts along a downward or upward segment, ending at a vertex.
Book use dominates the incoming rate and the next symbol rate. -/
inductive Trace : ℝ → ℝ → ℝ → Prop where
  | stop {w d : ℝ} (hd : 0 < d) (hw : d ≤ w) : Trace w d (log w - log d)
  | step {w r u d c : ℝ} (hr : 0 < r) (hw : r ≤ w) (hu : r ≤ u)
      (tail : Trace u d c) : Trace w d (log w - log r + c)
/-- Number of steps assigned to a pivot. -/
def load (p : E → I) (v : I) : ℝ := (univ.filter fun e => p e = v).card
/-- The costs `cost e` and volumes `s v` are numerical witnesses. For each `e`,
some `Trace` from `w (pivot e)` to `degree e` has cost at most `cost e`.
The mean cost is at least `log 2` and at least the mean log degree.
At each scale `j`, the volumes with `k v = j` sum to at most `size E`.
`Refinement.walkCertificate` requires the mean cost to equal the reference
tree's codebook entropy. Individual costs may differ from the path lengths.
The manuscript takes the costs from actual code paths and the volumes from
centroid pieces with disjoint leaf sets at each scale. -/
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
/-- Twice the log volume at the pivot of a step. -/
def radius (B : Certificate E I) (e : E) := 2 * log (B.s (B.pivot e))
/-- Fraction above a dyadic threshold. -/
def tailAt (r : E → ℝ) (i : ℕ) := av (fun e => if (2:ℝ)^i < r e then (1:ℝ) else 0)
end Transport

namespace Walk
open scoped Classical
variable {V : Type} [Fintype V] (Q : Chain V)
/-- Conductance relative to set size. -/
def phi (A : Finset V) := boundary Q A / A.card
/-- The chain on each remaining set is uniformly stationary. The selected
conductance is zero when a small zero-boundary part is available. The search
covers all nonempty positive sweeps through the specified time horizon. -/
structure Removal (k p r s b : ℝ) where
  State : Type
  [finite : Fintype State]
  chain : Chain State
  parts : Finset (Finset State)
  present : parts.Nonempty
  live : ∀ A ∈ parts, A.Nonempty
  cap : ∀ A ∈ parts, (A.card:ℝ) ≤ k
  budget : (∑ A ∈ parts, boundary chain A) ≤ (p/r) * ∑ A ∈ parts, (A.card:ℝ)
  residual : 0 < r ∧ 0 ≤ s ∧ s ≤ r
  chosen : Finset State
  nonempty : chosen.Nonempty
  bounded : (chosen.card:ℝ) ≤ 4*k^5
  charge : b = 2*(r-s)*phi chain chosen
  zero : ∀ A ∈ parts, boundary chain A = 0 → phi chain chosen = 0
  horizon : ℕ
  enough : ∀ A ∈ parts, 0 < phi chain A → 2*log k ≤ horizon * phi chain A
  best : ∀ x : State, ∀ t < horizon, ∀ u : ℝ, 0 ≤ u →
    let S := upper ((lazyStep chain)^[t] (point x)) u
    S.Nonempty → (S.card:ℝ) ≤ 4*k^5 → phi chain chosen ≤ phi chain S
/-- Removal steps with boundary budget parameter `p` and charges summing to `c`. -/
structure Run (k p c : ℝ) where
  count : ℕ
  r : ℕ → ℝ
  b : ℕ → ℝ
  start : r 0 = 1
  step : ∀ j < count, Removal k p (r j) (r (j+1)) (b j)
  account : c = ∑ j ∈ range count, b j
end Walk

namespace Refinement
open Grid Hier Walk
open scoped Classical
variable {U P I T : Type} [Fintype U] [Nonempty U] [DecidableEq U]
  [Fintype P] [Nonempty P] [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
variable (G : Regular U P) (L : ℕ → U → U) (m : ℕ)
/-- Observed crossing fraction. -/
def rateAt (i : ℕ) := av (split L G i)
/-- Weighted sum of squared crossing fractions. -/
def score := total m (fun i => (rateAt G L i)^2)
/-- At scale `i`, the run uses `Transport.tailAt (Transport.radius R) i` for
its boundary budget. The charges sum to the observed crossing rate `rateAt G L i`.
Each label class has the same size as some set chosen in that run.
The manuscript constructs the reference parts from the comparison code's
centroid tree and uses the removed sets as the label classes. -/
structure History (R : Transport.Certificate (U × P) I) where
  root : Fintype.card U ≤ limit m
  least : ∀ i < m, limit i < Fintype.card U
  runs : ∀ i < m, Run (limit i) (Transport.tailAt (Transport.radius R) i) (rateAt G L i)
  recorded : ∀ i (hi : i < m) (x : U), ∃ j, ∃ hj : j < (runs i hi).count,
    (univ.filter fun y => L i x = L i y).card = ((runs i hi).step j hj).chosen.card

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
  sorry

end Refinement

section
variable {U J I : Type} [Fintype U] [Fintype J] [Nonempty U] [Nonempty J]

/-- Exit contribution to the local entropy. -/
def h (r : ℝ) := f (1+r) - 2 * f r
/-- Local cost per unit of mass x at conditional exit rate r. -/
def localTerm (x r : ℝ) := (1-r) * log x + h r
/-- Slope of the entropy primitive at q. -/
def price (q : ℝ) := log q + 1
/-- Local term plus the linearized exit cost. -/
def charge (q x r : ℝ) := localTerm x r + price q * r
/-- Admissible interval for the slope at block strength a. -/
structure Tune (a q : ℝ) : Prop where
  big : 2000000 ≤ a
  pos : 0 < q
  lo : 1.30 * a + 4 ≤ price q
  hi : price q ≤ 1.30005 * a
/-- Charge of three full blocks with boundary five. -/
def ideal (a q : ℝ) := charge q 3 (5 / (3*a))
/-- Total exit mass of a perfect path packing in block units. -/
def target (a n : ℝ) := n * (5 / (3*a))
/-- Total charge after subtracting the tangent intercept. -/
def benchmark (a n : ℝ) := n * ideal a (target a n) - target a n
/-- The abstract set functions `strong` and `weak` satisfy the local bounds
`forest` and `simple` and the condition `pure` on triples. The real-valued
function `weak` may take negative values. The manuscript's graph construction
realizes these functions as counts of induced strong and weak edges. -/
structure Atoms (U : Type) where
  strong : Finset U → ℕ
  weak : Finset U → ℝ
  forest : ∀ S, S.card ≤ 32 → 0 < S.card → strong S + 1 ≤ S.card
  simple : ∀ S, S.card ≤ 32 → 2 * weak S ≤ (S.card : ℝ) * (S.card - (1:ℝ))
  pure : ∀ S, S.card = 3 → strong S = 2 → weak S = 0
/-- A path is a triple `S` with `G.strong S = 2`. -/
def Atoms.path (G : Atoms U) (S : Finset U) := S.card = 3 ∧ G.strong S = 2
/-- The value that `Blocks.whole` prescribes for the cut of `full S`. -/
def Atoms.boundary (G : Atoms U) (S : Finset U) : ℝ :=
  3 * S.card - 2 * (G.strong S : ℝ) - 0.002 * G.weak S
/-- A module specified by its slice at each position within a block. -/
abbrev ModuleSet (U J : Type) := J → Finset U
/-- Union of whole blocks. -/
def full (S : Finset U) : ModuleSet U J := fun _ => S
/-- Size in block units. -/
def mass (M : ModuleSet U J) : ℝ :=
  (∑ j, ((M j).card : ℝ)) / Fintype.card J
/-- A whole path module. -/
def canonical (G : Atoms U) (M : ModuleSet U J) :=
  ∃ S, G.path S ∧ M = full S
/-- Disjoint modules with positive mass covering every block position. -/
structure Partition (P : Finset I) (M : I → ModuleSet U J) : Prop where
  nonempty : ∀ i ∈ P, 0 < mass (M i)
  disjoint : ∀ j, (P : Set I).PairwiseDisjoint (fun i => M i j)
  total : ∀ j, ∑ i ∈ P, ((M i j).card : ℝ) = Fintype.card U
/-- Cut validity, exact whole-block cuts and repair of small split modules. -/
structure Blocks (G : Atoms U) (a : ℝ) (cut : ModuleSet U J → ℝ) : Prop where
  valid : ∀ M, 0 ≤ cut M ∧ cut M ≤ a * mass M
  whole : ∀ S, cut (full S) = G.boundary S
  repair : ∀ M, 0 < mass M → mass M < 32 → cut M < 128 →
    (∀ S, M ≠ full S) →
    ∃ S, |mass M - (S.card : ℝ)| ≤ 0.00001 ∧ G.boundary S + 0.001 ≤ cut M
/-- Conditional exit probability. -/
def ratio (a : ℝ) (cut : ModuleSet U J → ℝ) (M : ModuleSet U J) :=
  cut M / (a * mass M)
/-- Every disjoint path packing misses at least the fraction δ. -/
def PackingBound (G : Atoms U) (δ : ℝ) : Prop :=
  ∀ (I : Type) (P : Finset I) (S : I → Finset U),
    (P : Set I).PairwiseDisjoint S → (∀ i ∈ P, G.path (S i)) →
    ∑ i ∈ P, ((S i).card : ℝ) ≤ (1-δ) * Grid.size U
/-- Flat cost of a partition of the blocks. -/
def code (a : ℝ) (cut : ModuleSet U J → ℝ) (P : Finset I) (M : I → ModuleSet U J) :=
  expanded P (log (Grid.size U * Fintype.card J)) (fun i => (mass ∘ M) i / Grid.size U)
    (fun i => (mass ∘ M) i * (ratio a cut ∘ M) i / Grid.size U)
/-- Cost threshold for perfect packing. -/
def refCost (U J : Type) [Fintype U] [Fintype J] (a : ℝ) :=
  log (Grid.size U * Fintype.card J) - log (Grid.size U) + benchmark a (Grid.size U) / Grid.size U
/-- Existence of a disjoint cover by strong paths. -/
def Factor (G : Atoms U) : Prop :=
  ∃ (I : Type) (P : Finset I) (S : I → Finset U),
    (P : Set I).PairwiseDisjoint S ∧ (∀ i ∈ P, G.path (S i)) ∧
    ∑ i ∈ P, ((S i).card : ℝ) = Grid.size U
/-- Existence of a partition of cost at most the indicated threshold. -/
def HasCode (a : ℝ) (cut : ModuleSet U J → ℝ) (threshold : ℝ) : Prop :=
  ∃ (I : Type) (P : Finset I) (M : I → ModuleSet U J),
    Partition P M ∧ code a cut P M ≤ threshold
variable {G : Atoms U} {a : ℝ} {cut : ModuleSet U J → ℝ}
/-- A partition costs at most the benchmark exactly when all its modules are
canonical. Under `PackingBound G δ`, every partition costs at least
`0.0003 * δ` nats above the benchmark. -/
theorem blockGap (t : Tune a (target a (Grid.size U))) (B : Blocks G a cut) :
    (Factor G ↔ HasCode a cut (refCost U J a)) ∧
    ∀ (P : Finset I) (M : I → ModuleSet U J), Partition P M →
      (code a cut P M ≤ refCost U J a ↔ ∀ i ∈ P, canonical G (M i)) ∧
      ∀ δ, PackingBound G δ → refCost U J a + 0.0003*δ ≤ code a cut P M := by
  sorry

/-- A single test tolerating both additive and relative error on a prepared instance. -/
theorem blockTest (t : Tune a (target a (Grid.size U))) (B : Blocks G a cut)
    {δ ε b : ℝ} (he : 0 ≤ ε)
    (margin : ε * (log (Fintype.card J) + 3.2654) + b < 0.0003 * δ)
    (promise : Factor G ∨ PackingBound G δ)
    {P : Finset I} {M : I → ModuleSet U J} (p : Partition P M)
    (approx : ∀ K, HasCode a cut K → code a cut P M ≤ (1+ε)*K+b) :
    Factor G ↔ code a cut P M ≤ (1+ε)*refCost U J a+b := by
  sorry

end
end MapEquation
