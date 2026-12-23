import MapEquation.Hierarchy

/-! A pair of ordinary partitions controls the saving of an entire tree.
Neither cut is specified by a fixed tree depth. -/
noncomputable section
namespace MapEquation.Hier
open Real Finset Grid
set_option linter.unusedSectionVars false
variable {U T P S : Type*} [Fintype U] [Nonempty U] [DecidableEq U]
  [Fintype P] [Nonempty P] [Fintype T] [DecidableEq T]

def collision [DecidableEq S] (G : Regular U P) (c : U → S) :=
  av fun z : U × P => if c z.1 = c (G.nbr z.1 z.2) then (1:ℝ) else 0

def eligible (B : Tree U T) (a : ℝ) (x : U) :=
  insert {x} ((univ.image B.block).filter (fun A => x ∈ A ∧ volume A ≤ a))

theorem eligible_iff (B : Tree U T) (a : ℝ) (x : U) (A : Finset U) :
    A ∈ eligible B a x ↔ A = {x} ∨ (∃ t, B.block t = A) ∧ x ∈ A ∧ volume A ≤ a := by
  simp [eligible]

theorem largest (B : Tree U T) (a : ℝ) (x : U) :
    ∃ A ∈ eligible B a x, ∀ C ∈ eligible B a x, C ⊆ A := by
  obtain ⟨A,hA,h⟩ := exists_max_image (eligible B a x) Finset.card
    ⟨{x},mem_insert_self _ _⟩
  refine ⟨A,hA,fun C hc => ?_⟩
  have hu := h C hc
  have h1 : C ⊆ A ∨ A ⊆ C := by
    rw [eligible_iff] at hA hc
    rcases hA with rfl|⟨⟨i,rfl⟩,hi,_⟩ <;> rcases hc with rfl|⟨⟨j,rfl⟩,hj,_⟩
    · exact Or.inl (Subset.rfl)
    · exact Or.inr (singleton_subset_iff.mpr hj)
    · exact Or.inl (singleton_subset_iff.mpr hi)
    · exact B.nested j i x hj hi
  rcases h1 with ho|ho
  · exact ho
  · rw [Finset.eq_of_subset_of_card_le ho hu]

def cut (B : Tree U T) (a : ℝ) (x : U) := (largest B a x).choose

theorem cut_mem (B : Tree U T) (a : ℝ) (x : U) :
    cut B a x ∈ eligible B a x := (largest B a x).choose_spec.1

theorem cut_has (B : Tree U T) (a : ℝ) (x : U) : x ∈ cut B a x := by
  have h := (largest B a x).choose_spec.2 {x} (mem_insert_self _ _)
  exact singleton_subset_iff.mp h

theorem cut_small (B : Tree U T) {a : ℝ} (ha : 1 / size U ≤ a) (s : Finset U) :
    visits (cut B a) s ≤ a := by
  by_cases hs : ∃ x, cut B a x = s
  · obtain ⟨x,rfl⟩ := hs
    have hub : volume (cut B a x) ≤ a := by
      rcases (eligible_iff B a x _).mp (cut_mem B a x) with h | h
      · simpa [h, volume] using ha
      · exact h.2.2
    apply le_trans _ hub
    rw [vol_av]
    apply mono; intro y
    by_cases he : cut B a y = cut B a x
    · have hh := cut_has B a y
      rw [he] at hh
      simp [he,hh]
    · simp [he]
      split <;> norm_num
  · have h (x : U) : cut B a x ≠ s := fun he => hs ⟨x,he⟩
    have hh : 0 ≤ a := (one_div_nonneg.mpr (size_pos U).le).trans ha
    simpa only [visits, h, if_false, Grid.const] using hh

theorem cut_agree (B : Tree U T) (a : ℝ) (x y : U)
    (h : massOf B (B.join x y) ≤ a) : cut B a x = cut B a y := by
  have step (i j : U) (hi : i ∈ B.block (B.join x y)) (hj : j ∈ B.block (B.join x y)) :
      cut B a i ⊆ cut B a j := by
    have ht : B.block (B.join x y) ∈ eligible B a i :=
      (eligible_iff _ _ _ _).mpr (.inr ⟨⟨_, rfl⟩, hi, h⟩)
    have hm : j ∈ cut B a i := (largest B a i).choose_spec.2 _ ht hj
    apply (largest B a j).choose_spec.2
    rw [eligible_iff]
    rcases (eligible_iff _ _ _ _).mp (cut_mem B a i) with he|he
    · rw [he] at hm
      exact Or.inl (he.trans (by rw [mem_singleton.mp hm]))
    · exact Or.inr ⟨he.1,hm,he.2.2⟩
  exact Subset.antisymm (step x y (B.left x y) (B.right x y))
    (step y x (B.right x y) (B.left x y))

theorem two_cuts (G : Regular U P) (B : Tree U T) {a q : ℝ}
    (ha : 0 < a) (hu : a ≤ 1) (hq : 1 ≤ q) :
    log (size U) + log a - log q * collision G (cut B a) -
      log (size U) * collision G (cut B (a/q)) ≤ structural G B := by
  have hv (v : T) : 1 / size U ≤ massOf B v := by
    apply div_le_div_of_nonneg_right _ (size_pos U).le
    exact_mod_cast Finset.card_pos.mpr (B.nonempty v)
  have hq' := zero_lt_one.trans_le hq
  unfold collision structural
  rw [add_sub_assoc, add_sub_assoc, add_le_add_iff_left, ← scale, ← scale]
  conv_lhs => lhs; lhs; rw [← Grid.const (X := U × P) (log a)]
  rw [← av_sub, ← av_sub]
  apply mono
  intro z
  let v := B.join z.1 (G.nbr z.1 z.2)
  have hl := log_le_log (one_div_pos.mpr (size_pos U)) (hv v)
  rw [log_div one_ne_zero (size_pos U).ne', log_one] at hl
  have h₁ := cut_agree B a z.1 (G.nbr z.1 z.2)
  have h₂ := cut_agree B (a/q) z.1 (G.nbr z.1 z.2)
  change log a - log q * _ - log (size U) * _ ≤ log (massOf B v)
  by_cases f : massOf B v ≤ a/q
  · rw [if_pos (h₂ f)]
    split <;> linarith [log_nonpos ha.le hu, log_nonneg hq]
  · have h := log_le_log (div_pos ha hq') (le_of_not_ge f)
    rw [log_div ha.ne' hq'.ne'] at h
    by_cases c : massOf B v ≤ a
    · rw [if_pos (h₁ c)]
      split <;> linarith [log_size U]
    · have hc := log_le_log ha (le_of_not_ge c)
      split_ifs <;> linarith [log_size U,log_nonneg hq]

end MapEquation.Hier
