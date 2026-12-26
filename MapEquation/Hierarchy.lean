module

public import MapEquation.TailEntropy

/-! Arbitrary finite laminar codebooks. There is no bound on depth or arity.
A vertex symbol is read at its lowest containing book. -/
@[expose] public noncomputable section
namespace MapEquation.Hier
open Real Finset Grid
set_option linter.unusedSectionVars false
variable {U T P : Type*}

variable [Fintype U] [Nonempty U] [DecidableEq U] [Fintype P] [Nonempty P]
  [Fintype T] [DecidableEq T]

theorem vol_av (A : Finset U) : volume A = av (fun x => if x ∈ A then 1 else 0) := by
  simp [volume, av]

theorem vol_pos (A : Finset U) (ha : A.Nonempty) : 0 < volume A :=
  div_pos (by exact_mod_cast Finset.card_pos.mpr ha) (size_pos U)

theorem vol_mono {A B : Finset U} (h : A ⊆ B) : volume A ≤ volume B :=
  div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card h) (size_pos U).le

theorem vol_one (A : Finset U) : volume A ≤ 1 := by
  apply (div_le_one (size_pos U)).mpr
  unfold size
  exact_mod_cast card_le_univ A

theorem split_law (G : Regular U P) (B : Tree U T) (g : T → ℝ) :
    ∑ v, splitMass G B v * g v = av fun z => g (atBook G B z) := by
  unfold splitMass
  simp_rw [mul_comm _ (g _), ← scale]
  rw [sum_av]
  simp

theorem split_total (G : Regular U P) (B : Tree U T) : ∑ v, splitMass G B v = 1 := by
  simpa using split_law G B (fun _ => 1)

theorem tail_bound (G : Regular U P) (B : Tree U T) (v : T) :
    tail univ (massOf B) (splitMass G B) v ≤
      1 - massOf B v + exitOf G B v + splitMass G B v := by
  classical
  have h := split_law G B (fun w => if massOf B v ≤ massOf B w then (1:ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  unfold tail
  rw [h]
  let inside := fun z : U × P => if z.1 ∈ B.block v then (1:ℝ) else 0
  have hi : massOf B v = av inside := by
    rw [massOf, vol_av, prod_av]
    simp only [inside]
    congr 1
    funext x
    exact (Grid.const _).symm
  rw [hi]
  unfold exitOf flow splitMass
  conv_rhs => lhs; lhs; lhs; rw [← const (X := U × P) 1]
  rw [← av_sub, ← av_add, ← av_add]
  apply mono
  intro z
  rw [← hi]
  dsimp only [inside, atBook]
  by_cases hx : z.1 ∈ B.block v
  · by_cases hy : G.nbr z.1 z.2 ∈ B.block v
    · have hs := B.least _ _ _ hx hy
      have ht : massOf B v ≤ massOf B (B.join z.1 (G.nbr z.1 z.2)) →
          B.join z.1 (G.nbr z.1 z.2) = v := by
        intro hh
        apply B.inj
        apply Finset.eq_of_subset_of_card_le hs
        unfold massOf volume at hh
        have hc := (div_le_div_iff_of_pos_right (size_pos U)).mp hh
        exact_mod_cast hc
      simp only [hx, hy, not_true_eq_false, and_false, ite_true, ite_false]
      by_cases ha : massOf B v ≤ massOf B (B.join z.1 (G.nbr z.1 z.2)) <;>
        by_cases hb : B.join z.1 (G.nbr z.1 z.2) = v <;> norm_num [ha, hb]
      exact False.elim (hb (ht ha))
    · simp only [hx, hy, not_false_eq_true, and_self, ite_true]
      by_cases ha : massOf B v ≤ massOf B (B.join z.1 (G.nbr z.1 z.2)) <;>
        by_cases hb : B.join z.1 (G.nbr z.1 z.2) = v <;> norm_num [ha, hb]
  · simp only [hx, false_and, ite_false]
    by_cases ha : massOf B v ≤ massOf B (B.join z.1 (G.nbr z.1 z.2)) <;>
        by_cases hb : B.join z.1 (G.nbr z.1 z.2) = v <;> norm_num [ha, hb]

theorem structural_lower (G : Regular U P) (B : Tree U T) {γ : ℝ}
    (hg : 0 < γ) (h1 : γ ≤ 1) (spectral : Expands G γ) :
    structural G B + log γ - 1 ≤ mapCost G B := by
  have h := compare hg h1 (m := massOf B) (e := exitOf G B) (d := splitMass G B)
    (fun v => ⟨vol_pos _ (B.nonempty v), vol_one _⟩)
    (fun v => nonneg (fun _ => by split <;> norm_num))
    (fun v => nonneg (fun _ => by split <;> norm_num))
    (split_total G B) (fun v => spectral (B.block v)) (tail_bound G B)
  rw [split_law G B (fun v => log (massOf B v))] at h
  unfold structural mapCost
  linarith

end MapEquation.Hier
