import MapEquation.Peeling

/-! Main finite statements for the random-walk approximation. The unweighted graph is shared
by the cost comparison, the partition labels, and the constructed books.
The input records describe residual transitions and counting identities.
The computation of those records and the running time are hand proofs. -/
noncomputable section
namespace MapEquation.Refinement
open Finset Real Grid Walk Hier
open scoped Classical

variable {U P I T : Type} [Fintype U] [Nonempty U] [DecidableEq U]
  [Fintype P] [Nonempty P] [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
variable (G : Regular U P) (L : ℕ → U → U) (m : ℕ)

def rateAt (i : ℕ) := av (split L G i)
def score := total m (fun i => (rateAt G L i)^2)

theorem rate_nn (i : ℕ) : 0 ≤ rateAt G L i := Grid.nonneg (split_nn L G i)

theorem two_limit (i : ℕ) : 2 ≤ (limit i : ℝ) := by
  have h : (2:ℕ) ≤ 2^(2^i:ℕ) := Nat.le_self_pow (by positivity) _
  exact_mod_cast h

/-- The labels at scale i record removals on the corresponding chain.
Each output part has the size of a selected set. The reference partition
used in a run comes from the centroid tree of the comparison code. -/
structure History (R : Transport.Certificate (U × P) I) where
  root : Fintype.card U ≤ limit m
  least : ∀ i < m, limit i < Fintype.card U
  runs : ∀ i < m, Run (limit i) (Transport.tailAt (Transport.radius R) i) (rateAt G L i)
  recorded : ∀ i (hi : i < m) (x : U), ∃ j, ∃ hj : j < (runs i hi).count,
    (univ.filter fun y => L i x = L i y).card = ((runs i hi).step j hj).chosen.card

variable (R : Transport.Certificate (U × P) I)

theorem recorded_cap (D : History G L m R) : Cap L m (fun k => 4*k^5) := by
  intro i hi x
  obtain ⟨j,hj,hc⟩ := D.recorded i hi x
  rw [hc]
  exact_mod_cast ((D.runs i hi).step j hj).bounded

/-- Both the lower certificate and the bound for the actual entropy sum
follow from the same run history. No separator ratio, exit bound or
least-common-ancestor bound is a hypothesis. -/
theorem walk_code (D : History G L m R) (reference : Tree U T)
    (cost : av R.cost = mapCost G reference) (degrees : ∀ e, R.degree e = size P) :
    max (max (log 2) (log (size P))) (score G L m / 84672) ≤ mapCost G reference ∧
    ∃ π, Parents (tree L m) π ∧
      codebooks G (tree L m) π ≤ 1+8*log 2+12*log 2*total m (rateAt G L) ∧
      codebooks G (tree L m) π ≤ 7+3500*√((log (size U)/log 2)*mapCost G reference) := by
  have h (i : ℕ) (hi : i < m) :
      av (split L G i) ≤ 28*√(Transport.tailAt (Transport.radius R) i) :=
    run_bound (D.runs i hi) (two_limit i)
  have z := certificate R m (rateAt G L) (rate_nn G L) h
  have lower := R.entropy
  simp_rw [degrees,Grid.const] at lower
  rw [← cost]
  constructor
  · refine max_le (max_le R.minimum lower) ((div_le_iff₀ (by norm_num : (0:ℝ) < 84672)).mpr ?_)
    rw [mul_comm]
    exact z
  · obtain ⟨π,hπ⟩ := parents_exist (tree L m)
    refine ⟨π,hπ,?_⟩
    rw [codebooks_eq _ _ hπ]
    refine ⟨output G (tree L m) m (split L G) (split_nn L G)
      (walk_last L m G (recorded_cap G L m R D) D.root) (exit_sum L m G),?_⟩
    exact sqrt_bound R G (tree L m) m (split L G) _ (scale_room m _ D.least)
      (split_nn L G) (walk_last L m G (recorded_cap G L m R D) D.root) (exit_sum L m G) h

/-- A linear one-step condition suffices even if the previous partition
is revised. This does not assert existence of such labels. -/
theorem linear_code (root : Fintype.card U ≤ limit m) (cap : Cap L m (fun k => k^20))
    (q : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D) (start : q 0 = 1)
    (rates : ∀ i, q (i+1) = rateAt G L i)
    (step : ∀ i < m, q (i+1) ≤ q i/4 + D*Transport.tailAt (Transport.radius R) i) :
    mapCost G (tree L m) ≤ (50+6500*D)*av R.cost := by
  have hq : ∀ i, 0 ≤ q i := by
    rintro (_|i)
    · rw [start]; norm_num
    · rw [rates]; exact rate_nn _ _ _
  have hr := linear_profile R m q D hD start hq step
  apply cost_of_profile R G (tree L m) m (split L G) q D hD rates (split_nn L G)
    (port_last L m G cap root) _ hr
  simp_rw [rates]
  exact exit_sum L m G

/-- The conditional port theorem, including the case where there are
no crossing edges. x and y are the reference and computed port rates. -/
theorem port_code (root : Fintype.card U ≤ limit m) (cap : Cap L m (fun k => k^20))
    (q x y : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (start : q 0 = 1)
    (rates : ∀ i, q (i+1) = rateAt G L i)
    (hx : ∀ i < m, 0 ≤ x i) (hy : ∀ i < m, 0 ≤ y i)
    (comparison : ∀ i < m, 2*q i*x i ≤ (1+B)*Transport.tailAt (Transport.radius R) i)
    (rounding : ∀ i < m, y i ≤ 28*√(x i))
    (lift : ∀ i < m, q (i+1) ≤ 6*q i*y i) :
    mapCost G (tree L m) ≤ (50+6500*(14112*(1+B)))*av R.cost := by
  have hq : ∀ i, 0 ≤ q i := by
    rintro (_|i)
    · rw [start]; norm_num
    · rw [rates]; exact rate_nn _ _ _
  refine constant_cost R G (tree L m) m (split L G) q _ (by positivity)
    start rates (split_nn L G) (port_last L m G cap root) ?_ ?_
  · simp_rw [rates]
    exact exit_sum L m G
  · intro i hi
    exact port_step (hq i) (hq _) (hy i hi) (hx i hi) (comparison i hi)
      (rounding i hi) (lift i hi)

omit [DecidableEq U] in
/-- Arithmetic of the girth corollary. The tail hypothesis follows
from the irregular Moore bound applied to centroid pieces. -/
theorem girth_floor (g : ℕ) (hg : 4 ≤ g)
    (mass : (1:ℝ)/6 ≤ av (fun e =>
      if (↑((g-1)/2 : ℕ) : ℝ)/2 < Transport.radius R e then (1:ℝ) else 0)) :
    (g:ℝ)/2592 ≤ av R.cost := by
  have h : g ≤ 4*((g-1)/2) := by omega
  have h' : (g:ℝ) ≤ 4*(↑((g-1)/2 : ℕ) : ℝ) := by exact_mod_cast h
  linarith only [h',local_floor R _ mass]

end MapEquation.Refinement
