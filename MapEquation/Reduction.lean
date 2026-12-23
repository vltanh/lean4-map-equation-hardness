import MapEquation.Objective

/-! The atom graph is the regularized source graph. An atom has weighted
degree three. Strong edges have weight one, weak edges have weight 1/1000.
Only induced edge counts on sets of size at most 32 enter the sparsity
assumptions. A module is represented by its slices at the B block positions. -/
noncomputable section
namespace MapEquation
open Real Finset
variable {U J I : Type} [Fintype U] [Fintype J] [Nonempty J]

structure Atoms (U : Type) where
  strong : Finset U → ℕ
  weak : Finset U → ℝ
  forest : ∀ S, S.card ≤ 32 → 0 < S.card → strong S + 1 ≤ S.card
  simple : ∀ S, S.card ≤ 32 → 2 * weak S ≤ (S.card : ℝ) * (S.card - (1:ℝ))
  pure : ∀ S, S.card = 3 → strong S = 2 → weak S = 0

def Atoms.path (G : Atoms U) (S : Finset U) := S.card = 3 ∧ G.strong S = 2
def Atoms.boundary (G : Atoms U) (S : Finset U) : ℝ :=
  3 * S.card - 2 * (G.strong S : ℝ) - 0.002 * G.weak S

abbrev ModuleSet (U J : Type) := J → Finset U
def full (S : Finset U) : ModuleSet U J := fun _ => S
def mass (M : ModuleSet U J) : ℝ :=
  (∑ j, ((M j).card : ℝ)) / Fintype.card J

omit [Fintype U] in
@[simp] theorem mass_full (S : Finset U) : mass (full S : ModuleSet U J) = S.card := by
  have hc : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  simp [mass, full, mul_div_cancel_left₀ _ hc.ne']

def canonical (G : Atoms U) (M : ModuleSet U J) :=
  ∃ S, G.path S ∧ M = full S

/-- A partition is given by disjoint rows covering every position exactly once.
The two row conditions also allow simple checking of a lifted partition. -/
structure Partition (P : Finset I) (M : I → ModuleSet U J) : Prop where
  nonempty : ∀ i ∈ P, 0 < mass (M i)
  disjoint : ∀ j, (P : Set I).PairwiseDisjoint (fun i => M i j)
  total : ∀ j, ∑ i ∈ P, ((M i j).card : ℝ) = Fintype.card U

def size (U : Type) [Fintype U] : ℝ := Fintype.card U

theorem mass_sum {P : Finset I} {M : I → ModuleSet U J} (p : Partition P M) :
    ∑ i ∈ P, mass (M i) = size U := by
  have hc : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  unfold mass size
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  simp_rw [p.total]
  simp [mul_comm, hc.ne']

/-- Interface for a block replacement. A split module of small cut can be
rounded to a union of blocks. Rounding saves at least one physical edge. -/
structure Blocks (G : Atoms U) (a : ℝ) (cut : ModuleSet U J → ℝ) : Prop where
  valid : ∀ M, 0 ≤ cut M ∧ cut M ≤ a * mass M
  whole : ∀ S, cut (full S) = G.boundary S
  repair : ∀ M, 0 < mass M → mass M < 32 → cut M < 128 →
    (∀ S, M ≠ full S) →
    ∃ S, |mass M - (S.card : ℝ)| ≤ 0.00001 ∧ G.boundary S + 0.001 ≤ cut M

def ratio (a : ℝ) (cut : ModuleSet U J → ℝ) (M : ModuleSet U J) :=
  cut M / (a * mass M)

variable {G : Atoms U} {a : ℝ} {cut : ModuleSet U J → ℝ}

theorem Blocks.rounding (B : Blocks G a cut) {M : ModuleSet U J} (hp : 0 < mass M)
    (hx : mass M < 32) (hc : cut M < 128) : Nonempty (Round (mass M) (cut M) (canonical G M)) := by
  have h : ∃ S, |mass M - (S.card : ℝ)| ≤ 0.00001 ∧
      ((M = full S ∧ cut M = G.boundary S) ∨ G.boundary S + 0.001 ≤ cut M) := by
    by_cases hf : ∃ S, M = full S
    · obtain ⟨S,rfl⟩ := hf
      exact ⟨S, by simp; norm_num, .inl ⟨rfl, B.whole S⟩⟩
    · obtain ⟨S,hs,he⟩ := B.repair M hp hx hc (not_exists.mp hf)
      exact ⟨S,hs,.inr he⟩
  obtain ⟨S,hs,he⟩ := h
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  have h32 : S.card ≤ 32 := by
    have ht : (S.card:ℝ) < 33 := by linarith
    have hh : S.card < 33 := by exact_mod_cast ht
    omega
  refine ⟨⟨S.card, G.strong S, G.weak S, by linarith, by linarith, G.forest S h32,
    G.simple S h32, G.pure S, ?_, ?_, ?_⟩⟩
  · change G.boundary S ≤ cut M
    rcases he with h | h
    · exact h.2.ge
    · linarith
  · intro hz
    have h0 : 0 ≤ G.boundary S := by
      rw [← B.whole]
      exact (B.valid _).1
    rcases he with h | h
    · rw [h.1, mass_full, hz] at hp
      simp at hp
    · linarith
  · intro h3 h2 hg
    rcases he with h | h
    · exact False.elim (hg ⟨S, ⟨h3,h2⟩, h.1⟩)
    · unfold Atoms.boundary at h
      rw [G.pure S h3 h2, h3, h2] at h
      norm_num at h
      linarith

variable {P : Finset I} {M : I → ModuleSet U J}

theorem Blocks.certify (B : Blocks G a cut) (ha : 0 < a) (p : Partition P M) :
    Certificate P (mass ∘ M) (ratio a cut ∘ M) (canonical G ∘ M) a (size U) := by
  have hr (i : I) (hi : i ∈ P) : a * mass (M i) * ratio a cut (M i) = cut (M i) :=
    mul_div_cancel₀ _ (mul_pos ha (p.nonempty i hi)).ne'
  refine ⟨mass_sum p, p.nonempty, ?_, ?_, ?_⟩
  · intro i hi
    have hx := mul_pos ha (p.nonempty i hi)
    exact ⟨div_nonneg (B.valid _).1 hx.le, (div_le_one hx).mpr (B.valid _).2⟩
  · intro i hi hg
    obtain ⟨S, ⟨h3,h2⟩, he⟩ := hg
    simp only [Function.comp_apply, he, ratio, mass_full, B.whole, Atoms.boundary,
      G.pure S h3 h2, h3, h2]
    norm_num
    ring
  · intro i hi hx hc
    simp only [Function.comp_apply, hr i hi] at hc ⊢
    exact B.rounding (p.nonempty i hi) hx hc

/-- A source gap bounds all packings, without requiring a maximal one. -/
def PackingBound (G : Atoms U) (δ : ℝ) : Prop :=
  ∀ (I : Type) (P : Finset I) (S : I → Finset U),
    (P : Set I).PairwiseDisjoint S → (∀ i ∈ P, G.path (S i)) →
    ∑ i ∈ P, ((S i).card : ℝ) ≤ (1-δ) * size U

theorem decode {δ : ℝ} (h : PackingBound G δ) (p : Partition P M) :
    covered P (mass ∘ M) (canonical G ∘ M) ≤ (1-δ) * size U := by
  classical
  let j := Classical.arbitrary J
  let F := P.filter (canonical G ∘ M)
  have hd : (F : Set I).PairwiseDisjoint (fun i => M i j) :=
    (p.disjoint j).subset (show (F : Set I) ⊆ (P : Set I) from fun _ hi => (mem_filter.mp hi).1)
  have hg (i : I) (hi : i ∈ F) : G.path (M i j) ∧ mass (M i) = (M i j).card := by
    obtain ⟨S,hS,hM⟩ := (mem_filter.mp hi).2
    rw [hM, mass_full]
    exact ⟨hS,rfl⟩
  apply le_trans _ (h I F _ hd (fun i hi => (hg i hi).1))
  unfold covered
  rw [← sum_filter]
  exact le_of_eq (sum_congr rfl fun i hi => (hg i hi).2)

def code (a : ℝ) (cut : ModuleSet U J → ℝ) (P : Finset I) (M : I → ModuleSet U J) :=
  expanded P (log (size U * Fintype.card J)) (fun i => (mass ∘ M) i / size U)
    (fun i => (mass ∘ M) i * (ratio a cut ∘ M) i / size U)

def refCost (U J : Type) [Fintype U] [Fintype J] (a : ℝ) :=
  log (size U * Fintype.card J) - log (size U) + benchmark a (size U) / size U

variable [Nonempty U]

theorem soundness (t : Tune a (target a (size U))) (B : Blocks G a cut)
    {δ : ℝ} (h : PackingBound G δ) (p : Partition P M) :
    refCost U J a + 0.0001 * δ ≤ code a cut P M := by
  have hn : 0 < size U := by unfold size; exact_mod_cast Fintype.card_pos
  exact gap t (B.certify (by linarith [t.big]) p) hn _ δ (decode h p)

theorem optimum_iff (t : Tune a (target a (size U))) (B : Blocks G a cut)
    (p : Partition P M) :
    code a cut P M ≤ refCost U J a ↔ ∀ i ∈ P, canonical G (M i) := by
  have hn : 0 < size U := by unfold size; exact_mod_cast Fintype.card_pos
  have c := B.certify (by linarith [t.big]) p
  unfold code refCost
  rw [normalize P (mass ∘ M) (ratio a cut ∘ M) _ _ hn c.total,
    add_le_add_iff_left, div_le_div_iff_of_pos_right hn]
  exact equality_iff t c

theorem lift_paths (t : Tune a (target a (size U))) (B : Blocks G a cut)
    (S : I → Finset U) (hd : (P : Set I).PairwiseDisjoint S)
    (hp : ∀ i ∈ P, G.path (S i)) (hs : ∑ i ∈ P, ((S i).card : ℝ) = size U) :
    ∃ N : I → ModuleSet U J, Partition P N ∧ code a cut P N = refCost U J a := by
  let N : I → ModuleSet U J := fun i => full (S i)
  have p : Partition P N := by
    refine ⟨fun i hi => ?_, fun _ => hd, fun _ => hs⟩
    simp [N, (hp i hi).1]
  refine ⟨N, p, ?_⟩
  have hn : 0 < size U := by unfold size; exact_mod_cast Fintype.card_pos
  have c := B.certify (by linarith [t.big]) p
  have he := completeness c (fun i hi => ⟨S i, hp i hi, rfl⟩)
  unfold code refCost
  rw [normalize P (mass ∘ N) (ratio a cut ∘ N) _ _ hn c.total, he]

end MapEquation
