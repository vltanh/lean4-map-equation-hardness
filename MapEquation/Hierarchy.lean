import MapEquation.TailEntropy

/-! Arbitrary finite laminar codebooks. There is no bound on depth or arity.
A vertex symbol is read at its lowest containing book. -/
noncomputable section
namespace MapEquation.Hier
open Real Finset Grid
set_option linter.unusedSectionVars false
variable {U T P : Type*}

structure Tree (U T : Type*) where
  block : T → Finset U
  nonempty : ∀ v, (block v).Nonempty
  inj : Function.Injective block
  nested : ∀ v w x, x ∈ block v → x ∈ block w → block v ⊆ block w ∨ block w ⊆ block v
  join : U → U → T
  left : ∀ x y, x ∈ block (join x y)
  right : ∀ x y, y ∈ block (join x y)
  least : ∀ x y v, x ∈ block v → y ∈ block v → block (join x y) ⊆ block v

variable [Fintype U] [Nonempty U] [DecidableEq U] [Fintype P] [Nonempty P]
  [Fintype T] [DecidableEq T]

def volume (A : Finset U) : ℝ := (A.card : ℝ) / size U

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

def flow (G : Regular U P) (A : Finset U) :=
  av fun z : U × P => if z.1 ∈ A ∧ G.nbr z.1 z.2 ∉ A then (1:ℝ) else 0

def Expands (G : Regular U P) (γ : ℝ) :=
  ∀ A : Finset U, γ * volume A * (1-volume A) ≤ flow G A

def massOf (B : Tree U T) (v : T) := volume (B.block v)
def exitOf (G : Regular U P) (B : Tree U T) (v : T) := flow G (B.block v)
def atBook (G : Regular U P) (B : Tree U T) (z : U × P) := B.join z.1 (G.nbr z.1 z.2)
def splitMass (G : Regular U P) (B : Tree U T) (v : T) :=
  av fun z => if atBook G B z = v then (1:ℝ) else 0

/-- Expanded hierarchical code length in nats, including the full vertex entropy. -/
def mapCost (G : Regular U P) (B : Tree U T) :=
  log (size U) + ∑ v, charge (exitOf G B v) (splitMass G B v)

/-- Structural entropy written using the least common ancestor of a random edge. -/
def structural (G : Regular U P) (B : Tree U T) :=
  log (size U) + av fun z => log (massOf B (atBook G B z))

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
  change (if av inside ≤ massOf B (atBook G B z) then (1:ℝ) else 0) ≤ _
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
      simp only [hx, hy, not_true_eq_false, and_false, if_true, if_false]
      split_ifs with ha hb <;> norm_num
      exact False.elim (hb (ht ha))
    · simp only [hx, hy, not_false_eq_true, and_self, if_true]
      split_ifs <;> norm_num
  · simp only [hx, false_and, if_false]
    split_ifs <;> norm_num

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
