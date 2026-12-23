import MapEquation.Hierarchy

/-! The usual codebook expression as a sum of unnormalized Shannon
entropies. The cost identity is proved for arbitrary laminar trees. -/
noncomputable section
namespace MapEquation.Hier
open Real Finset Grid
set_option linter.unusedSectionVars false
open scoped Classical
variable {U T P : Type*} [Fintype U] [Nonempty U] [DecidableEq U]
  [Fintype P] [Nonempty P] [Fintype T] [DecidableEq T]

/-- The root can be sent to itself. Its outgoing flow is zero. -/
def Parents (B : Tree U T) (π : T → T) :=
  ∀ u v, B.block u ⊂ B.block v →
    B.block u ⊂ B.block (π u) ∧ B.block (π u) ⊆ B.block v

theorem parents_exist (B : Tree U T) : ∃ π, Parents B π := by
  suffices ∀ u, ∃ p, ∀ v, B.block u ⊂ B.block v →
      B.block u ⊂ B.block p ∧ B.block p ⊆ B.block v from Classical.axiomOfChoice this
  intro u
  let A := univ.filter fun w => B.block u ⊂ B.block w
  by_cases h : A.Nonempty
  · obtain ⟨p,hp,hm⟩ := exists_min_image A (fun w => (B.block w).card) h
    have hpu := (mem_filter.mp hp).2
    refine ⟨p,fun v hv => ⟨hpu,?_⟩⟩
    obtain ⟨x,hx⟩ := B.nonempty u
    rcases B.nested p v x (hpu.1 hx) (hv.1 hx) with h'|h'
    · exact h'
    · have he := Finset.eq_of_subset_of_card_le h'
        (hm v (mem_filter.mpr ⟨mem_univ _,hv⟩))
      rw [he]
  · exact ⟨u, fun v hv => False.elim (h ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)⟩

theorem proper_of_exit (B : Tree U T) {π : T → T} (hp : Parents B π)
    {u : T} {x y : U} (hx : x ∈ B.block u) (hy : y ∉ B.block u) :
    B.block u ⊂ B.block (π u) := by
  have hs : ¬ B.block (B.join x y) ⊆ B.block u := fun h => hy (h (B.right x y))
  exact (hp u _ ⟨(B.nested u _ x hx (B.left x y)).resolve_right hs,hs⟩).1

/-- If x is read strictly below v there is a unique immediate subbook
of v containing x. -/
theorem next_book (B : Tree U T) {π : T → T} (hp : Parents B π)
    {v : T} {x : U} (hx : x ∈ B.block v) (hn : B.join x x ≠ v) :
    ∃ u, π u = v ∧ x ∈ B.block u ∧ B.block u ⊂ B.block v ∧
      ∀ w, x ∈ B.block w → B.block w ⊂ B.block v → B.block w ⊆ B.block u := by
  let A := univ.filter fun w => x ∈ B.block w ∧ B.block w ⊂ B.block v
  have hh := B.least x x v hx hx
  have ha : A.Nonempty := ⟨B.join x x, mem_filter.mpr ⟨mem_univ _,B.left _ _,
    hh,fun he => hn (B.inj (Subset.antisymm hh he))⟩⟩
  obtain ⟨u,hu,hm⟩ := exists_max_image A (fun w => (B.block w).card) ha
  obtain ⟨hxu,huv⟩ := (mem_filter.mp hu).2
  have hm' (w : T) (hxw : x ∈ B.block w) (hw : B.block w ⊂ B.block v) :
      B.block w ⊆ B.block u := by
    rcases B.nested w u x hxw hxu with h|h
    · exact h
    · rw [Finset.eq_of_subset_of_card_le h (hm w (mem_filter.mpr ⟨mem_univ _,hxw,hw⟩))]
  refine ⟨u,?_,hxu,huv,hm'⟩
  obtain ⟨h1,h2⟩ := hp u v huv
  apply B.inj
  apply Subset.antisymm h2
  by_contra he
  exact h1.2 (hm' _ (h1.1 hxu) ⟨h2,he⟩)

def crosses (B : Tree U T) (u : T) (x y : U) : ℝ :=
  if x ∈ B.block u ∧ y ∉ B.block u then 1 else 0

theorem symbol_step (B : Tree U T) {π : T → T} (hp : Parents B π)
    (v : T) (x y : U) :
    (∑ u, if π u = v then crosses B u x y else 0) + (if B.join x x = v then 1 else 0) =
      crosses B v x y + (if B.join x y = v then 1 else 0) := by
  have sub (w : T) (hw : π w = v) (hx : x ∈ B.block w) (hy : y ∉ B.block w) :
      B.block w ⊂ B.block v := hw ▸ proper_of_exit B hp hx hy
  by_cases hx : x ∈ B.block v
  · by_cases leaf : B.join x x = v
    · have hz (w : T) (hw : π w = v) : crosses B w x y = 0 := by
        unfold crosses
        split
        · rename_i h
          have ht := B.least x x w h.1 h.1
          rw [leaf] at ht
          exact False.elim ((sub w hw h.1 h.2).2 ht)
        · rfl
      have hh : B.join x y = v ↔ y ∈ B.block v := by
        refine ⟨fun he => he ▸ B.right x y, fun hy => ?_⟩
        have h := B.least x x (B.join x y) (B.left _ _) (B.left _ _)
        rw [leaf] at h
        exact B.inj (Subset.antisymm (B.least _ _ _ hx hy) h)
      have zero : (∑ w, if π w = v then crosses B w x y else 0) = 0 := by
        apply sum_eq_zero; intro w _; split; exact hz w (by assumption); rfl
      rw [zero]
      by_cases hy : y ∈ B.block v <;> simp [leaf,crosses,hx,hh,hy]
    obtain ⟨u,hu,hxu,huv,hm⟩ := next_book B hp hx leaf
    have uniq (w : T) (hw : π w = v) (hne : w ≠ u) : crosses B w x y = 0 := by
      unfold crosses
      split
      · rename_i h
        have hwu := hm w h.1 (sub w hw h.1 h.2)
        have hh := (hp w u ⟨hwu,fun he => hne (B.inj (Subset.antisymm hwu he))⟩).2
        rw [hw] at hh
        exact False.elim (huv.2 hh)
      · rfl
    rw [sum_eq_single u, if_pos hu, if_neg leaf, add_zero]
    · by_cases hy : y ∈ B.block v
      · have he : B.join x y = v ↔ y ∉ B.block u := by
          constructor
          · intro h h'
            have hj := B.least _ _ u hxu h'
            rw [h] at hj
            exact huv.2 hj
          · intro h
            have hj := B.least _ _ v hx hy
            by_contra hne
            exact h (hm _ (B.left x y) ⟨hj,fun he => hne (B.inj (Subset.antisymm hj he))⟩
              (B.right x y))
        simp [crosses,hxu,hx,hy,he]
      · have hn : y ∉ B.block u := fun h => hy (huv.1 h)
        have he : B.join x y ≠ v := fun h => hy (h ▸ B.right x y)
        simp [crosses,hxu,hx,hy,hn,he]
    · intro w _ hn; split; exact uniq w (by assumption) hn; rfl
    · simp
  · have hn (z : U) : B.join x z ≠ v := fun h => hx (h ▸ B.left x z)
    rw [sum_eq_zero]
    · simp [crosses,hx,hn]
    · intro w _
      split
      · rename_i hw
        unfold crosses
        split
        · rename_i h
          exact False.elim (hx ((sub w hw h.1 h.2).1 h.1))
        · rfl
      · rfl


def tokens {A : Type*} [Fintype A] (p : A → T) (w : A → ℝ) (v : T) :=
  ∑ i, if p i = v then w i else 0

theorem token_sum {A : Type*} [Fintype A] (p : A → T) (w : A → ℝ) :
    ∑ v, tokens p w v = ∑ i, w i := by
  unfold tokens; rw [sum_comm]; simp

def leaves (B : Tree U T) (x : U) := B.join x x
def useRate (G : Regular U P) (B : Tree U T) (π : T → T) (v : T) :=
  exitOf G B v + (tokens π (exitOf G B) v + tokens (leaves B) (uniform U) v)

theorem use_eq (G : Regular U P) (B : Tree U T) {π : T → T} (hp : Parents B π) (v : T) :
    useRate G B π v = 2 * exitOf G B v + splitMass G B v := by
  have hc : tokens π (exitOf G B) v =
      av (fun z : U × P => ∑ u, if π u = v then crosses B u z.1 (G.nbr z.1 z.2) else 0) := by
    rw [← sum_av]
    apply sum_congr rfl
    intro u _
    by_cases hu : π u = v
    · simp only [hu,if_true]; rfl
    · simp [hu]
  have hl : tokens (leaves B) (uniform U) v =
      av (fun z : U × P => if B.join z.1 z.1 = v then (1:ℝ) else 0) := by
    rw [prod_av]
    trans av (fun x : U => if B.join x x = v then (1:ℝ) else 0)
    · simp only [av, div_eq_mul_inv, sum_mul, ite_mul, one_mul, zero_mul, tokens, leaves, uniform]
    · congr 1
      funext x
      exact (Grid.const _).symm
  rw [useRate,hc,hl,← av_add]
  simp_rw [symbol_step B hp v]
  rw [av_add]
  change exitOf G B v + (exitOf G B v + splitMass G B v) = _
  ring

/-- Sum of rate-weighted codebook entropies. A book contains an exit,
the entry symbols for each child, and its direct vertex symbols. -/
def codebooks (G : Regular U P) (B : Tree U T) (π : T → T) :=
  ∑ v, (f (useRate G B π v) - f (exitOf G B v) -
      tokens π (fun u => f (exitOf G B u)) v -
      tokens (leaves B) (fun x => f (uniform U x)) v)

theorem codebooks_eq (G : Regular U P) (B : Tree U T) {π : T → T} (hp : Parents B π) :
    codebooks G B π = mapCost G B := by
  have hh : ∑ x, f (uniform U x) = -log (size U) := by
    simp only [uniform, f, log_inv, sum_const, card_univ, nsmul_eq_mul]
    change size U * ((size U)⁻¹ * -log (size U)) = _
    rw [← mul_assoc, mul_inv_cancel₀ (size_pos U).ne', one_mul]
  unfold codebooks mapCost charge
  simp_rw [use_eq G B hp]
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, token_sum, token_sum,
    hh, sum_sub_distrib, ← mul_sum]
  ring

end MapEquation.Hier
