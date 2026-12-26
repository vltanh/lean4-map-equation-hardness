module

public import MapEquation.Cycles

/-! Derivation of the rounding hypotheses directly from adjacency.
All vertices have two cycle neighbors and a matching neighbor. -/
@[expose] public noncomputable section
namespace MapEquation.Cycles
open Finset Rows
open scoped Classical
variable {U R C : Type} [Fintype U] [Fintype R] [Fintype C]
variable {G : Atoms U} {D : Wiring U R C}

/-- No row has two external endpoints. Any two distinct rows are both
linked to every row except at most four, including themselves. -/
structure Geometry (D : Wiring U R C) : Prop where
  port : ∀ u i, ∃ j, ∀ k, k ≠ j → (D.mate (u,i,k)).1 = u
  dense : ∀ u i k, i ≠ k → ∃ skip : Finset R, skip.card ≤ 4 ∧
    ∀ t, t ∉ skip →
      (∃ j l, D.mate (u,t,j) = (u,i,l)) ∧ (∃ j l, D.mate (u,t,j) = (u,k,l))

def moved (D : Wiring U R C) (M : Box U R C) (S : Finset U) (v : V U R C) :=
  if (D.mate v).1 = v.1 then (0:ℝ) else |mark (full S) v - mark M v|

variable {M : Box U R C} {S : Finset U}

omit [Fintype U] [Fintype R] [Fintype C] in
lemma loss (v : V U R C) :
    |mark (full S) v - mark (full S) (D.mate v)| ≤
      |mark M v - mark M (D.mate v)| + moved D M S v + moved D M S (D.mate v) := by
  by_cases he : (D.mate v).1 = v.1
  · by_cases hv : v.1 ∈ S <;> simp [moved, D.involution, he, mark, full, hv]
  · unfold moved
    rw [ite_eq_right he, D.involution, ite_eq_right (Ne.symm he)]
    have h₁ := abs_sub_le (mark (full S) v) (mark M v) (mark (full S) (D.mate v))
    have h₂ := abs_sub_le (mark M v) (mark M (D.mate v)) (mark (full S) (D.mate v))
    rw [abs_sub_comm (mark M (D.mate v))] at h₂
    linarith

lemma moved_le (g : Geometry D) (h : consistent M S) :
    ∑ v, moved D M S v ≤ defects M := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := R) (α₂ := C)]
  refine sum_le_sum fun u _ => sum_le_sum fun i _ => ?_
  obtain ⟨j,hj⟩ := g.port u i
  rw [sum_eq_single j]
  · by_cases hm : mixed M u i
    · rw [ite_eq_left hm]
      unfold moved mark
      split_ifs <;> norm_num
    · by_cases hu : u ∈ S <;> simp [moved, mark, full, hm, h u i j hm, hu]
  · intro k _ hk
    simp [moved, hj k hk]
  · simp

lemma port_bound (g : Geometry D) (base : Realizes G D) (h : consistent M S) :
    1000 * G.boundary S ≤ jumps D M + defects M := by
  have he := sum_le_sum (s := univ) fun v _ => loss (D := D) (M := M) (S := S) v
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp D.mate (moved D M S)] at he
  rw [← base]
  unfold jumps
  linarith [moved_le g h]

variable [Nonempty R] [Nonempty C]

omit [Fintype U] [Nonempty R] in
lemma row_link (g : Geometry D) (u : U) (i k : R)
    (hi : solid M u i) (hk : vacant M u k) :
    (Fintype.card R : ℝ) - damage M u ≤
      (∑ t, ∑ j, |mark M (u,t,j) - mark M (D.mate (u,t,j))|) + 4 := by
  have hne : i ≠ k := by
    rintro rfl
    exact hk _ (hi (Classical.arbitrary C))
  obtain ⟨skip,hs,hlink⟩ := g.dense u i k hne
  let cost := fun t => ∑ j, |mark M (u,t,j) - mark M (D.mate (u,t,j))|
  have ht (t : R) : 1 ≤ (if mixed M u t then (1:ℝ) else 0) +
      cost t + (if t ∈ skip then 1 else 0) := by
    have hc : 0 ≤ cost t := sum_nonneg fun _ _ => abs_nonneg _
    by_cases hx : t ∈ skip
    · rw [ite_eq_left hx]
      split_ifs <;> linarith
    rw [ite_eq_right hx]
    by_cases hm : mixed M u t
    · rw [ite_eq_left hm]
      linarith
    rw [ite_eq_right hm]
    obtain ⟨⟨j,l,hj⟩,⟨j',l',hj'⟩⟩ := hlink t hx
    have hl (z : C) : |mark M (u,t,z) - mark M (D.mate (u,t,z))| ≤ cost t := by
      unfold cost
      exact single_le_sum (f := fun a => |mark M (u,t,a) - mark M (D.mate (u,t,a))|)
        (fun a _ => abs_nonneg _) (mem_univ z)
    by_cases hf : solid M u t
    · have hz := hl j'
      rw [hj'] at hz
      simp [mark, hf j', hk l'] at hz
      simpa using hz
    · have hv : vacant M u t := by_contra (fun h => hm ⟨hf,h⟩)
      have hz := hl j
      rw [hj] at hz
      simp [mark, hv j, hi l] at hz
      simpa using hz
  have he := sum_le_sum (s := univ) fun t _ => ht t
  rw [sum_add_distrib, sum_add_distrib, sum_boole (fun t => t ∈ skip)] at he
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter] at he
  have hsr : (skip.card:ℝ) ≤ 4 := by exact_mod_cast hs
  unfold damage
  dsimp [cost] at he
  linarith

lemma rowCuts (g : Geometry D) (base : Realizes G D)
    (big : (6400000000:ℝ) ≤ Fintype.card R) :
    Nonempty (RowCuts G (strength R C 1) (cut D 1)) := by
  refine ⟨⟨big, fun M => valid D M (by norm_num), ?_, jumps D, jumps_nn D, ?_, ?_,
    fun _ _ h => port_bound g base h⟩⟩
  · intro S
    rw [whole, base]
    ring
  · intro M
    unfold cut
    linarith [cycles D M]
  · intro M u i k hi hk
    have hj : (∑ t, ∑ j, |mark M (u,t,j) - mark M (D.mate (u,t,j))|) ≤ 2 * jumps D M := by
      unfold jumps
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (α₁ := R) (α₂ := C)]
      apply single_le_sum (a := u) _ (mem_univ u)
      exact fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    unfold cut
    linarith [row_link g u i k hi hk, rings_nn D M]

theorem unit_blocks (g : Geometry D) (base : Realizes G D)
    (big : (6400000000:ℝ) ≤ Fintype.card R) :
    Blocks G (strength R C 1) (cut D 1) :=
  Rows.blocks (rowCuts g base big).some

variable {E : Wiring U Unit C}

omit [Nonempty R] in
theorem weighted_blocks (base : Realizes G E) {w : ℝ} (hw : 64000 ≤ w) :
    Blocks G (strength Unit C w) (cut E w) := by
  refine ⟨fun M => valid E M (by linarith), ?_, ?_⟩
  · intro S
    rw [whole, base]
    ring
  · intro M _ _ hc hn
    let S := M ((),Classical.arbitrary C)
    have h : consistent M S := by
      intro u i j hm
      cases i
      constructor
      · intro hj
        by_contra hx
        exact hm ⟨fun hs => hx (hs _), fun hv => hv j hj⟩
      · intro hx
        by_contra hj
        exact hm ⟨fun hs => hj (hs _), fun hv => hv _ hx⟩
    have hd := costs_one h (hn S)
    have hr : 2 ≤ rings E M := by linarith [cycles E M]
    unfold cut at hc
    linarith [mul_le_mul hw hr (by norm_num) (by linarith), jumps_nn E M]

end MapEquation.Cycles
