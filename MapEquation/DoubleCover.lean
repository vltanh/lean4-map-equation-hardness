module

public import MapEquation.Reduction

/-! A concrete loopless bipartite realization. Each atom has two vertices.
The matching edge has weight (a-3)/2. For every other pair u,v the link
from the left copy of u to the right copy of v has weight W u v / 2. -/
@[expose] public noncomputable section
namespace MapEquation
open Finset
variable {U : Type} [Fintype U] [DecidableEq U] {G : Atoms U}

structure Matrix (G : Atoms U) where
  W : U → U → ℝ
  symm : ∀ i j, W i j = W j i
  diag : ∀ i, W i i = 0
  nonneg : ∀ i j, 0 ≤ W i j
  regular : ∀ i, ∑ j, W i j = 3
  counts : ∀ S : Finset U, (∑ i ∈ S, ∑ j ∈ S, W i j) =
    2 * (G.strong S : ℝ) + 0.002 * G.weak S

namespace Matrix
variable (D : Matrix G) (a : ℝ)

def link (i j : U) : ℝ := (D.W i j + if i = j then a-3 else 0) / 2

theorem symmetric (i j : U) : D.link a i j = D.link a j i := by
  rw [link, link, D.symm]
  simp only [eq_comm (a := i)]

theorem degree (i : U) : ∑ j, D.link a i j = a / 2 := by
  simp_rw [link, div_eq_mul_inv]
  rw [← sum_mul, sum_add_distrib, D.regular]
  simp

theorem link_nonneg (ha : 3 ≤ a) (i j : U) : 0 ≤ D.link a i j := by
  unfold link
  split_ifs <;> linarith [D.nonneg i j]

/-- The two directions together count each crossing edge once. -/
def across (S T : Finset U) := ∑ i ∈ S, ∑ j ∈ univ \ T, D.link a i j
def cut (M : ModuleSet U Bool) :=
  D.across a (M false) (M true) + D.across a (M true) (M false)

theorem across_nonneg (ha : 3 ≤ a) (S T : Finset U) : 0 ≤ D.across a S T :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => D.link_nonneg a ha i j

theorem across_eq (S T : Finset U) :
    D.across a S T = S.card * (a/2) - ∑ i ∈ S, ∑ j ∈ T, D.link a i j := by
  unfold across
  simp_rw [sum_sdiff_eq_sub (subset_univ T), D.degree, sum_sub_distrib]
  simp

theorem across_le (ha : 3 ≤ a) (S T : Finset U) : D.across a S T ≤ S.card * (a/2) := by
  rw [D.across_eq]
  exact sub_le_self _ (sum_nonneg fun i _ => sum_nonneg fun j _ => D.link_nonneg a ha i j)

theorem across_diag (S : Finset U) : D.across a S S = G.boundary S / 2 := by
  have hi (i : U) (hi : i ∈ S) :
      ∑ j ∈ S, D.link a i j = ((∑ j ∈ S, D.W i j) + (a - 3)) / 2 := by
    simp_rw [link, div_eq_mul_inv]
    rw [← sum_mul, sum_add_distrib]
    simp [hi]
  rw [D.across_eq, sum_congr rfl hi]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_add_distrib, D.counts, sum_const, nsmul_eq_mul]
  unfold Atoms.boundary
  ring

theorem mismatch (ha : 3 ≤ a) (S T : Finset U) (h : ¬ S ⊆ T) :
    (a-3)/2 ≤ D.across a S T := by
  obtain ⟨i,his,hit⟩ := not_subset.mp h
  have hi : i ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ _,hit⟩
  have hn := D.link_nonneg a ha
  calc
    _ = D.link a i i := by simp [link, D.diag]
    _ ≤ ∑ j ∈ univ \ T, D.link a i j := single_le_sum (fun j _ => hn i j) hi
    _ ≤ D.across a S T := single_le_sum (fun k _ => sum_nonneg fun j _ => hn k j) his

theorem blocks (ha : 260 ≤ a) : Blocks G a (D.cut a) := by
  have h : 3 ≤ a := by linarith
  constructor
  · intro M
    unfold cut
    refine ⟨add_nonneg (D.across_nonneg a h _ _) (D.across_nonneg a h _ _), ?_⟩
    simp [mass]
    linarith [D.across_le a h (M false) (M true), D.across_le a h (M true) (M false)]
  · intro S
    simp [cut, full, D.across_diag]
  · intro M _ _ hc hs
    have hne : M false ≠ M true := by
      intro he
      apply hs (M true)
      funext k
      cases k
      · exact he
      · rfl
    unfold cut at hc
    by_cases hsub : M false ⊆ M true
    · have hrev : ¬ M true ⊆ M false := fun hh => hne (Subset.antisymm hsub hh)
      linarith [D.mismatch a h _ _ hrev, D.across_nonneg a h (M false) (M true)]
    · linarith [D.mismatch a h _ _ hsub, D.across_nonneg a h (M true) (M false)]

variable [Nonempty U]

theorem doubleCover_gap {I : Type} {P : Finset I} {M : I → ModuleSet U Bool}
    (t : Tune a (target a (Grid.size U))) {δ : ℝ} (h : PackingBound G δ)
    (p : Partition P M) :
    refCost U Bool a + 0.0003 * δ ≤ code a (D.cut a) P M :=
  soundness t (D.blocks a (by linarith [t.big])) h p

theorem doubleCover_exact {I : Type} {P : Finset I} {M : I → ModuleSet U Bool}
    (t : Tune a (target a (Grid.size U))) (p : Partition P M) :
    code a (D.cut a) P M ≤ refCost U Bool a ↔ ∀ i ∈ P, canonical G (M i) :=
  optimum_iff t (D.blocks a (by linarith [t.big])) p

end Matrix
end MapEquation
