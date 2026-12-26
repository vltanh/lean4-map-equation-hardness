module

public import MapEquation.Rows

/-! A finite undirected graph built of cycles and a perfect matching.
Each cycle is one transitive permutation. Matching edges are counted with
a factor 1/2 because the involution lists each edge twice. -/
@[expose] public noncomputable section
namespace MapEquation.Cycles
open Finset Rows
open scoped Classical
variable {U R C : Type} [Fintype U] [Fintype R] [Fintype C]

abbrev V (U R C : Type) := U × R × C

structure Wiring (U R C : Type) where
  next : Equiv.Perm C
  transitive : ∀ j k, ∃ l : ℕ, next^[l] j = k
  mate : Equiv.Perm (V U R C)
  involution : ∀ v, mate (mate v) = v
  free : ∀ v, mate v ≠ v

def mark (M : Box U R C) (v : V U R C) : ℝ :=
  if v.1 ∈ M v.2 then 1 else 0

def rings (D : Wiring U R C) (M : Box U R C) :=
  ∑ u, ∑ i, ∑ j, |mark M (u,i,j) - mark M (u,i,D.next j)|

def jumps (D : Wiring U R C) (M : Box U R C) :=
  (∑ v, |mark M v - mark M (D.mate v)|) / 2

def cut (D : Wiring U R C) (w : ℝ) (M : Box U R C) :=
  (w * rings D M + jumps D M) / 1000

def strength (R C : Type) [Fintype R] [Fintype C] (w : ℝ) :=
  (2*w+1) * (Fintype.card (R × C) : ℝ) / 1000

variable (D : Wiring U R C) (M : Box U R C)

omit [Fintype U] [Fintype R] [Fintype C] in
lemma mark_nn (v : V U R C) : 0 ≤ mark M v := by
  unfold mark
  split_ifs <;> norm_num

lemma total : (∑ v, mark M v) = ∑ j, ((M j).card : ℝ) := by
  rw [Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun j _ => (cardinal (M j)).symm

lemma rings_nn : 0 ≤ rings D M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma jumps_nn : 0 ≤ jumps D M :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

lemma jumps_le : jumps D M ≤ ∑ v, mark M v := by
  have h : (∑ v, |mark M v - mark M (D.mate v)|) ≤
      ∑ v, (mark M v + mark M (D.mate v)) := by
    refine sum_le_sum fun v _ => abs_le.mpr ?_
    constructor <;> linarith [mark_nn M v, mark_nn M (D.mate v)]
  rw [sum_add_distrib, Equiv.sum_comp D.mate] at h
  unfold jumps
  linarith

lemma rings_le : rings D M ≤ 2 * ∑ v, mark M v := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := R) (α₂ := C), mul_sum]
  refine sum_le_sum fun u _ => sum_le_sum fun i _ => ?_
  have h : (∑ j, |mark M (u,i,j) - mark M (u,i,D.next j)|) ≤
      ∑ j, (mark M (u,i,j) + mark M (u,i,D.next j)) := by
    refine sum_le_sum fun j _ => abs_le.mpr ?_
    constructor <;> linarith [mark_nn M (u,i,j),mark_nn M (u,i,D.next j)]
  rw [sum_add_distrib, Equiv.sum_comp D.next (fun j => mark M (u,i,j))] at h
  rw [← mul_sum]
  linarith

variable [Nonempty R] [Nonempty C]

lemma valid {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ cut D w M ∧ cut D w M ≤ strength R C w * mass M := by
  have h := mul_le_mul_of_nonneg_left (rings_le D M) hw
  have h' := jumps_le D M
  rw [total M] at h h'
  have hc : (0:ℝ) < Fintype.card (R × C) := by exact_mod_cast Fintype.card_pos
  unfold cut strength mass
  constructor
  · exact div_nonneg (add_nonneg (mul_nonneg hw (rings_nn D M)) (jumps_nn D M)) (by norm_num)
  · rw [div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ hc.ne']
    linarith

omit [Fintype U] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] in
lemma crossing {u : U} {i : R} (h : mixed M u i) :
    ∃ j, u ∈ M (i,j) ∧ u ∉ M (i,D.next j) := by
  by_contra! hc
  apply h.2
  intro j hj
  apply h.1
  intro k
  obtain ⟨l,rfl⟩ := D.transitive j k
  induction l with
  | zero => exact hj
  | succ l ih => rw [Function.iterate_succ_apply']; exact hc _ ih

omit [Fintype U] [Fintype R] [Nonempty R] [Nonempty C] in
lemma row_bound (u : U) (i : R) :
    2 * (if mixed M u i then (1:ℝ) else 0) ≤
       ∑ j, |mark M (u,i,j) - mark M (u,i,D.next j)| := by
  split_ifs with h
  · obtain ⟨j,hj,hk⟩ := crossing D M h
    let d := fun k => mark M (u,i,k) - mark M (u,i,D.next k)
    have he : ∑ k, d k = 0 := by
      unfold d
      rw [sum_sub_distrib, Equiv.sum_comp D.next (fun k => mark M (u,i,k)), sub_self]
    have hs := single_le_sum (f := fun k => |d k| + d k)
      (fun k _ => by linarith [neg_le_abs (d k)]) (mem_univ j)
    have hd : d j = 1 := by simp [d, mark, hj, hk]
    rw [sum_add_distrib, he, hd, abs_one] at hs
    change 2 * (1:ℝ) ≤ ∑ k, |d k|
    linarith
  · rw [mul_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _

omit [Nonempty R] [Nonempty C] in
lemma cycles : 2 * defects M ≤ rings D M := by
  unfold defects damage
  simp_rw [mul_sum]
  exact sum_le_sum fun u _ => sum_le_sum fun i _ => row_bound D M u i

omit [Nonempty R] [Nonempty C] in
lemma whole (w : ℝ) (S : Finset U) :
    cut D w (full S) = jumps D (full S) / 1000 := by
  have h : rings D (full S) = 0 := by
    unfold rings
    refine sum_eq_zero fun u _ => sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases h : u ∈ S <;> simp [mark, full, h]
  simp [cut,h]

/-- The only quotient data required of the matching is how many links
cross each union of blocks. This is independent of the cyclic orders. -/
def Realizes (G : Atoms U) (D : Wiring U R C) : Prop :=
  ∀ S, jumps D (full S) = 1000 * G.boundary S

end MapEquation.Cycles
