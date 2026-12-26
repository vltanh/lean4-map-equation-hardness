module

public import Mathlib.Data.Finset.Basic

/-! Local path replacement after fixing the paths that avoid the old edge
and the three new vertices. All labels are drawn from a common enlarged
vertex type. X,Y list the possible extensions beyond u,v, respectively. -/
@[expose] public section
namespace MapEquation.Subdivision
open Finset
variable {V : Type} [DecidableEq V]

structure Edge (V : Type) [DecidableEq V] where
  u : V
  v : V
  a : V
  b : V
  c : V
  X : V → Prop
  Y : V → Prop
  uv : u ≠ v
  extL : ∀ x, X x → x ≠ u ∧ x ≠ v
  extR : ∀ y, Y y → y ≠ u ∧ y ≠ v
  distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c
  fresh : ∀ t, t = u ∨ t = v ∨ X t ∨ Y t → t ≠ a ∧ t ≠ b ∧ t ≠ c

variable (e : Edge V)

inductive Old : Finset V → Prop
  | left (x) (hx : e.X x) : Old {x,e.u,e.v}
  | right (y) (hy : e.Y y) : Old {e.u,e.v,y}

inductive New : Finset V → Prop
  | center : New {e.a,e.b,e.c}
  | left : New {e.u,e.a,e.b}
  | right : New {e.b,e.c,e.v}
  | outerL (x) (hx : e.X x) : New {x,e.u,e.a}
  | outerR (y) (hy : e.Y y) : New {e.c,e.v,y}

/-- F is the set of vertices still free after fixing a common packing. -/
inductive Fits (P : Finset V → Prop) : ℕ → Finset V → Prop
  | nil (F) : Fits P 0 F
  | add {n F T} (ht : P T) (sub : T ⊆ F) (rest : Fits P n (F \ T)) :
      Fits P (n+1) F

theorem disjoint_pair {S T F : Finset V} (hs : (New e) S) (ht : (New e) T)
    (h1 : S ⊆ F) (h2 : T ⊆ F \ S) :
    Fits (Old e) 1 F ∧ (e.a ∈ S ∪ T ∧ e.c ∈ S ∪ T) := by
  have d : ∀ i, i ∈ S → i ∈ T → False :=
    fun _ h h' => (mem_sdiff.mp (h2 h')).2 h
  have h3 := h2.trans sdiff_subset
  cases hs <;> cases ht <;>
    first
    | (exfalso; apply d e.a <;> simp <;> done)
    | (exfalso; apply d e.b <;> simp <;> done)
    | (exfalso; apply d e.c <;> simp; done)
    | (simp only [insert_subset_iff, singleton_subset_iff] at h1 h3
       refine ⟨?_, by simp⟩
       first
       | (refine Fits.add (Old.left _ (by assumption)) ?_ (Fits.nil _)
          simp only [insert_subset_iff, singleton_subset_iff]
          grind)
       | (refine Fits.add (Old.right _ (by assumption)) ?_ (Fits.nil _)
          simp only [insert_subset_iff, singleton_subset_iff]
          grind))

theorem backward {F : Finset V} {n : ℕ} (h : Fits (New e) (n+1) F) : Fits (Old e) n F := by
  cases h with
  | @add _ _ S hs h1 r =>
    cases r with
    | nil => exact Fits.nil _
    | @add _ _ T ht h2 r' =>
      obtain ⟨h,ha,hc⟩ := disjoint_pair e hs ht h1 h2
      cases r' with
      | nil => exact h
      | @add _ _ A hu h3 _ =>
        have ha' := mem_union.mp ha
        have hc' := mem_union.mp hc
        have avoid : ∀ i, (i ∈ S ∨ i ∈ T) → i ∉ A := by
          intro i hi hi'
          obtain ⟨hi₁,hi₂⟩ := mem_sdiff.mp (h3 hi')
          exact hi.elim (mem_sdiff.mp hi₁).2 hi₂
        have a := avoid e.a ha'
        have c := avoid e.c hc'
        cases hu <;> simp_all

theorem forward {F : Finset V} {n : ℕ} (h : Fits (Old e) n F)
    (ha : e.a ∈ F) (hb : e.b ∈ F) (hc : e.c ∈ F) : Fits (New e) (n+1) F := by
  have huv := e.uv
  obtain ⟨hab,hac,hbc⟩ := e.distinct
  obtain ⟨hua,hub,huc⟩ := e.fresh e.u (by simp)
  obtain ⟨hva,hvb,hvc⟩ := e.fresh e.v (by simp)
  cases h with
  | nil =>
    exact Fits.add New.center (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨ha,hb,hc⟩) (Fits.nil _)
  | add ht h1 r =>
    cases r with
    | add ht' h2 _ =>
      cases ht <;> cases ht' <;>
        exact False.elim ((mem_sdiff.mp (h2 (show e.u ∈ _ by simp))).2 (by simp))
    | nil =>
      cases ht with
      | left x hx =>
        have he := e.extL x hx
        obtain ⟨hxa,hxb,hxc⟩ := e.fresh x (by simp [hx])
        simp only [insert_subset_iff, singleton_subset_iff] at h1
        refine Fits.add (New.outerL x hx) ?_ (Fits.add New.right ?_ (Fits.nil _))
        all_goals simp only [insert_subset_iff, singleton_subset_iff, mem_sdiff,
          mem_insert, mem_singleton]
        all_goals grind
      | right y hy =>
        have he := e.extR y hy
        obtain ⟨hya,hyb,hyc⟩ := e.fresh y (by simp [hy])
        simp only [insert_subset_iff, singleton_subset_iff] at h1
        refine Fits.add (New.outerR y hy) ?_ (Fits.add New.left ?_ (Fits.nil _))
        all_goals simp only [insert_subset_iff, singleton_subset_iff, mem_sdiff,
          mem_insert, mem_singleton]
        all_goals grind

theorem plus_one {F : Finset V} (n : ℕ)
    (ha : e.a ∈ F) (hb : e.b ∈ F) (hc : e.c ∈ F) :
    Fits (Old e) n F ↔ Fits (New e) (n+1) F :=
  ⟨fun h => forward e h ha hb hc, backward e⟩

end MapEquation.Subdivision
