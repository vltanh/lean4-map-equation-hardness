import MapEquation.WalkProgress

/-! Common refinements as actual laminar codebooks. A book is its leaf
set, so identical sets arising at different scales occur only once.
No compatibility between the input partitions is required. -/
noncomputable section
namespace MapEquation.Refinement
open Finset Real Grid Hier Walk
open scoped Classical
set_option linter.unusedSectionVars false

variable {U P : Type} [Fintype U] [Nonempty U] [DecidableEq U]
  [Fintype P] [Nonempty P]
variable (L : ℕ → U → U) (m : ℕ)

def layer (i : ℕ) (x : U) : Finset U :=
  univ.filter fun y => ∀ j, i ≤ j → j < m → L j x = L j y

theorem mem_layer (i : ℕ) (x y : U) :
    y ∈ layer L m i x ↔ ∀ j, i ≤ j → j < m → L j x = L j y := by
  simp [layer]

theorem self_mem (i : ℕ) (x : U) : x ∈ layer L m i x :=
  (mem_layer _ _ _ _ _).mpr fun _ _ _ => rfl

theorem rebase {i : ℕ} {x y : U} (h : y ∈ layer L m i x) :
    layer L m i x = layer L m i y := by
  ext z
  rw [mem_layer,mem_layer]
  have a := (mem_layer _ _ _ _ _).mp h
  exact ⟨fun b j u v => (a j u v).symm.trans (b j u v),
    fun b j u v => (a j u v).trans (b j u v)⟩

theorem nested_layers {i j : ℕ} (ij : i ≤ j) (x : U) :
    layer L m i x ⊆ layer L m j x := by
  intro y hy
  exact (mem_layer _ _ _ _ _).mpr fun k hk h =>
    (mem_layer _ _ _ _ _).mp hy k (ij.trans hk) h

theorem top_mem (x y : U) : y ∈ layer L m m x :=
  (mem_layer _ _ _ _ _).mpr fun _ h h' => False.elim (not_lt.mpr h h')

def first (x y : U) : ℕ := Nat.find (show ∃ i, y ∈ layer L m i x from ⟨m,top_mem L m x y⟩)

theorem first_mem (x y : U) : y ∈ layer L m (first L m x y) x :=
  Nat.find_spec (show ∃ i, y ∈ layer L m i x from ⟨m,top_mem L m x y⟩)

theorem first_le {x y : U} {i : ℕ} (h : y ∈ layer L m i x) : first L m x y ≤ i :=
  Nat.find_min' (show ∃ i, y ∈ layer L m i x from ⟨m,top_mem L m x y⟩) h

theorem first_bound (x y : U) : first L m x y ≤ m := first_le L m (top_mem L m x y)

theorem last_cut {i : ℕ} {x y : U} (a : first L m x y = i+1) :
    i < m ∧ L i x ≠ L i y := by
  have b := first_bound L m x y
  refine ⟨by omega,fun eq => ?_⟩
  have u : y ∈ layer L m i x := by
    apply (mem_layer _ _ _ _ _).mpr
    intro j hj h
    rcases hj.eq_or_lt with rfl|lt
    · exact eq
    · exact (mem_layer _ _ _ _ _).mp (first_mem L m x y) j (by omega) h
  have := first_le L m u
  omega

abbrev Book := {s : Finset U // ∃ i ≤ m, ∃ x, s = layer L m i x}

def tree : Tree U (Book L m) where
  block := Subtype.val
  nonempty := by
    rintro ⟨s, i, _, x, rfl⟩
    exact ⟨x,self_mem _ _ _ _⟩
  inj := Subtype.val_injective
  nested := by
    rintro ⟨s,i,_,u,rfl⟩ ⟨t,j,_,v,rfl⟩ x h g
    change layer L m i u ⊆ layer L m j v ∨ layer L m j v ⊆ layer L m i u
    rw [rebase L m h,rebase L m g]
    exact (le_total i j).imp (fun a => nested_layers _ _ a x) (fun a => nested_layers _ _ a x)
  join x y := ⟨layer L m (first L m x y) x,_,first_bound _ _ _ _,x,rfl⟩
  left x _ := self_mem _ _ _ x
  right x y := first_mem _ _ x y
  least := by
    rintro x y ⟨s,i,_,u,rfl⟩ hx hy
    change layer L m (first L m x y) x ⊆ layer L m i u
    change y ∈ layer L m i u at hy
    rw [rebase L m hx] at hy ⊢
    exact nested_layers _ _ (first_le _ _ hy) _

/-- The coarsest level at which a book was present is immaterial.
Any witnessing index works for counting exits. -/
def index (v : Book L m) := v.property.choose

theorem at_index {v : Book L m} {x : U} (h : x ∈ v.val) :
    v.val = layer L m (index L m v) x := by
  obtain ⟨u,hu⟩ := v.property.choose_spec.2
  rw [hu] at h ⊢
  exact rebase L m h

theorem count_bound (x y : U) :
    (∑ v, crosses (tree L m) v x y) ≤ (first L m x y : ℝ) := by
  let S := univ.filter fun v : Book L m => x ∈ v.val ∧ y ∉ v.val
  have h : S.card ≤ (range (first L m x y)).card := by
    apply card_le_card_of_injOn (index L m)
    · intro v hv
      obtain ⟨hx,hy⟩ := (mem_filter.mp hv).2
      apply mem_range.mpr
      by_contra! a
      exact hy ((at_index L m hx).symm ▸ nested_layers L m a x (first_mem L m x y))
    · intro u hu v hv he
      apply Subtype.ext
      rw [at_index L m (mem_filter.mp hu).2.1,at_index L m (mem_filter.mp hv).2.1,he]
  rw [card_range] at h
  have e : (∑ v, crosses (tree L m) v x y) = (S.card:ℝ) := by
    change (∑ v : Book L m, if x ∈ v.val ∧ y ∉ v.val then (1:ℝ) else 0) = _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [e]
  exact_mod_cast h

variable (G : Regular U P)

def split (i : ℕ) (e : U × P) : ℝ :=
  if L i e.1 = L i (G.nbr e.1 e.2) then 0 else 1

theorem split_nn (i : ℕ) (e : U × P) : 0 ≤ split L G i e := by
  unfold split
  split <;> norm_num

theorem exit_sum :
    ∑ v, exitOf G (tree L m) v ≤ total m (fun i => av (split L G i)) := by
  let g := fun e : U × P => total m (fun i => split L G i e)
  have e : av g = total m (fun i => av (split L G i)) := by
    unfold g total
    simp_rw [← scale]
    unfold av
    simp only [div_eq_mul_inv,← sum_mul]
    rw [sum_comm]
  rw [← e]
  unfold exitOf flow
  rw [sum_av]
  apply Grid.mono
  intro z
  refine (count_bound L m z.1 (G.nbr z.1 z.2)).trans ?_
  have pos : ∀ i ∈ range m, 0 ≤ (2:ℝ)^i * split L G i z :=
    fun i _ => mul_nonneg (by positivity) (split_nn _ _ _ _)
  unfold g total
  cases h : first L m z.1 (G.nbr z.1 z.2) with
  | zero => simpa using sum_nonneg pos
  | succ i =>
    obtain ⟨hi,hne⟩ := last_cut L m h
    refine le_trans ?_ (single_le_sum pos (mem_range.mpr hi))
    rw [split,if_neg hne,mul_one]
    exact_mod_cast (Nat.lt_two_pow_self (n := i))


theorem bottom (x : U) : ((tree L m).join x x).val = layer L m 0 x := by
  change layer L m (first L m x x) x = _
  rw [Nat.eq_zero_of_le_zero (first_le L m (self_mem L m 0 x))]

/-- No book mixes vertex and submodule symbols. All the vertices in
the book where x is read are themselves read in that same book. -/
theorem pure_books (x y : U) (hy : y ∈ ((tree L m).join x x).val) :
    (tree L m).join x x = (tree L m).join y y := by
  apply Subtype.ext
  rw [bottom] at hy
  rw [bottom,bottom,rebase L m hy]

theorem depth (x : U) :
    (univ.filter (fun v : Book L m => x ∈ v.val)).card ≤ m+1 := by
  conv_rhs => rw [← card_range (m+1)]
  apply card_le_card_of_injOn (index L m)
  · intro v _
    exact mem_range.mpr (Nat.lt_succ_of_le v.property.choose_spec.1)
  · intro u hu v hv he
    apply Subtype.ext
    rw [at_index L m (mem_filter.mp hu).2,at_index L m (mem_filter.mp hv).2,he]

def limit (i : ℕ) : ℕ := 2^(2^i:ℕ)

theorem log_limit (i : ℕ) : log (limit i) = (2:ℝ)^i * log 2 := by
  unfold limit
  rw [Nat.cast_pow,log_pow]
  push_cast
  rfl

def Cap (enlarge : ℕ → ℕ) :=
  ∀ i < m, ∀ x, (univ.filter fun y => L i x = L i y).card ≤ enlarge (limit i)

theorem cap_layer {f : ℕ → ℕ} (cap : Cap L m f) (root : Fintype.card U ≤ f (limit m))
    {j : ℕ} (hj : j ≤ m) (x : U) : (layer L m j x).card ≤ f (limit j) := by
  rcases hj.eq_or_lt with rfl|h
  · exact (card_le_univ _).trans root
  · refine (card_le_card ?_).trans (cap j h x)
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_layer _ _ _ _ _).mp hy j le_rfl h⟩

theorem bits_eq (e : U × P) :
    bits G (tree L m) e =
    log ((layer L m (first L m e.1 (G.nbr e.1 e.2)) e.1).card) / log 2 := by
  have hx : 0 < (((tree L m).block (atBook G (tree L m) e)).card:ℝ) :=
    by exact_mod_cast card_pos.mpr ((tree L m).nonempty _)
  unfold bits massOf volume
  rw [log_div hx.ne' (size_pos U).ne',add_sub_cancel]
  rfl

theorem walk_last (cap : Cap L m (fun k => 4*k^5)) (root : Fintype.card U ≤ limit m)
    (e : U × P) : bits G (tree L m) e ≤ 7 ∨
      ∃ i < m, 1 ≤ split L G i e ∧ bits G (tree L m) e ≤ 2+10*(2:ℝ)^i := by
  let j := first L m e.1 (G.nbr e.1 e.2)
  have hroot : Fintype.card U ≤ 4*(limit m)^5 := by
    have h : limit m ≤ (limit m)^5 := Nat.le_self_pow (by norm_num) _
    omega
  have s := cap_layer L m cap hroot (first_bound L m e.1 (G.nbr e.1 e.2)) e.1
  have a : 0 < ((layer L m j e.1).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (layer L m j e.1).Nonempty from ⟨e.1,self_mem _ _ _ _⟩)
  have h := log_le_log a (Nat.cast_le.mpr s)
  have hl : 0 < log 2 := by linarith [log_two_gt_d9]
  have hk (i : ℕ) : 0 < (limit i:ℝ) := by unfold limit; positivity
  change log _ ≤ log ((↑(4*limit j^5 : ℕ)):ℝ) at h
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by norm_num) (pow_ne_zero 5 (hk j).ne'),log_pow,log_limit] at h
  have two : log (↑(4:ℕ)) = 2*log 2 := by
    norm_num
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    ring
  rw [two] at h
  have b : bits G (tree L m) e ≤ 2+5*(2:ℝ)^j := by
    rw [bits_eq,div_le_iff₀ hl]
    change log ((layer L m j e.1).card) ≤ _
    push_cast at h
    linarith
  cases a' : j with
  | zero => left; rw [a'] at b; norm_num at b; exact b
  | succ i =>
    obtain ⟨hi,ne⟩ := last_cut L m a'
    refine Or.inr ⟨i,hi,by rw [split,if_neg ne],?_⟩
    rw [a',pow_succ] at b
    linarith


theorem port_last (cap : Cap L m (fun k => k^20)) (root : Fintype.card U ≤ limit m)
    (e : U × P) : bits G (tree L m) e ≤ 20 ∨
      ∃ i < m, 1 ≤ split L G i e ∧ bits G (tree L m) e ≤ 40*(2:ℝ)^i := by
  let j := first L m e.1 (G.nbr e.1 e.2)
  have hroot : Fintype.card U ≤ (limit m)^20 := root.trans (Nat.le_self_pow (by norm_num) _)
  have s := cap_layer L m cap hroot (first_bound L m e.1 (G.nbr e.1 e.2)) e.1
  have a : 0 < ((layer L m j e.1).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (layer L m j e.1).Nonempty from ⟨e.1,self_mem _ _ _ _⟩)
  have h := log_le_log a (Nat.cast_le.mpr s)
  have hl : 0 < log 2 := by linarith [log_two_gt_d9]
  change log _ ≤ log ((↑(limit j^20 : ℕ)):ℝ) at h
  rw [Nat.cast_pow,log_pow,log_limit] at h
  have b : bits G (tree L m) e ≤ 20*(2:ℝ)^j := by
    rw [bits_eq,div_le_iff₀ hl]
    change log ((layer L m j e.1).card) ≤ _
    push_cast at h
    linarith
  cases a' : j with
  | zero => left; rw [a'] at b; norm_num at b; exact b
  | succ i =>
    obtain ⟨hi,ne⟩ := last_cut L m a'
    refine Or.inr ⟨i,hi,by rw [split,if_neg ne],?_⟩
    rw [a',pow_succ] at b
    linarith

theorem scale_room (n : ℕ) (least : ∀ i < m, limit i < n) :
    (2:ℝ)^m-1 ≤ 2*(log (n:ℝ) / log 2) := by
  have hl : 0 < log 2 := by linarith [log_two_gt_d9]
  rw [← mul_div_assoc,le_div_iff₀ hl]
  cases m with
  | zero => simpa using (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (log_natCast_nonneg n))
  | succ t =>
    have ht := least t (Nat.lt_succ_self t)
    have hk : 0 < (limit t:ℝ) := by unfold limit; positivity
    have h := log_le_log hk (Nat.cast_le.mpr ht.le)
    rw [log_limit] at h
    rw [pow_succ]
    linarith

end MapEquation.Refinement
