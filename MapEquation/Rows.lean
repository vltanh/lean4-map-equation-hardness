module

public import MapEquation.Reduction

/-! Rounding for blocks made of long cycles. A row is one cycle at one atom.
The graph-specific counting interface is RowCuts below. -/
@[expose] public noncomputable section
namespace MapEquation.Rows
open Finset
open scoped Classical
variable {U R C : Type} [Fintype U] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
abbrev Box (U R C : Type) := ModuleSet U (R × C)

def solid (M : Box U R C) (u : U) (i : R) := ∀ j, u ∈ M (i,j)
def vacant (M : Box U R C) (u : U) (i : R) := ∀ j, u ∉ M (i,j)
def mixed (M : Box U R C) (u : U) (i : R) := ¬solid M u i ∧ ¬vacant M u i

def damage (M : Box U R C) (u : U) : ℝ :=
  ∑ i, if mixed M u i then (1:ℝ) else 0
def defects (M : Box U R C) : ℝ := ∑ u, damage M u
def chosen (M : Box U R C) := univ.filter (fun u => ∃ i, solid M u i)

def consistent (M : Box U R C) (S : Finset U) : Prop :=
  ∀ u i j, ¬mixed M u i → (u ∈ M (i,j) ↔ u ∈ S)

/-- All cuts except 'cut' are in physical edge counts. The pin inequality
counts edges from intact rows to two oppositely colored intact rows.
The port inequality charges at most one endpoint per mixed row. -/
structure RowCuts (G : Atoms U) (a : ℝ) (cut : Box U R C → ℝ) where
  rows : (6400000000:ℝ) ≤ Fintype.card R
  valid : ∀ M, 0 ≤ cut M ∧ cut M ≤ a * mass M
  whole : ∀ S, cut (full S) = G.boundary S
  external : Box U R C → ℝ
  nonneg : ∀ M, 0 ≤ external M
  cycles : ∀ M, 2 * defects M + external M ≤ 1000 * cut M
  pin : ∀ M u i k, solid M u i → vacant M u k →
    (Fintype.card R : ℝ) - damage M u ≤ 2000 * cut M + 4
  ports : ∀ M S, consistent M S → 1000 * G.boundary S ≤ external M + defects M

variable {G : Atoms U} {a : ℝ} {cut : Box U R C → ℝ} {M : Box U R C} {S : Finset U}

omit [Fintype U] [Fintype C] [Nonempty R] [Nonempty C] in
theorem damage_nonneg (M : Box U R C) (u : U) : 0 ≤ damage M u :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [Fintype C] [Nonempty R] [Nonempty C] in
theorem damage_le (M : Box U R C) (u : U) : damage M u ≤ defects M :=
  single_le_sum (fun v _ => damage_nonneg M v) (mem_univ u)

omit [Fintype C] [Nonempty R] [Nonempty C] in
theorem costs_one (h : consistent M S) (hne : M ≠ full S) : 1 ≤ defects M := by
  by_contra! hd
  apply hne
  funext ⟨i,j⟩
  ext u
  apply h u i j
  intro hi
  have hh : (if mixed M u i then (1:ℝ) else 0) ≤ damage M u := by
    unfold damage
    exact single_le_sum (f := fun k => if mixed M u k then (1:ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (mem_univ i)
  rw [ite_eq_left hi] at hh
  exact (not_le.mpr hd) (hh.trans (damage_le M u))

omit [Nonempty R] [Nonempty C] in
theorem pinning (D : RowCuts G a cut) (hc : cut M < 128) : consistent M (chosen M) := by
  intro u i j hi
  simp only [chosen, mem_filter, mem_univ, true_and]
  have no : ∀ k, solid M u k → ¬ vacant M u i := by
    intro k hk hv
    linarith [D.pin M u k i hk hv, D.rows, damage_le M u, D.cycles M, D.nonneg M]
  constructor
  · intro h
    exact ⟨i, by_contra fun hn => hi ⟨hn, fun hv => hv j h⟩⟩
  · rintro ⟨k,hk⟩
    by_contra hn
    exact hi ⟨fun hs => hn (hs j), no k hk⟩

omit [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] in
theorem cardinal (T : Finset U) :
    (T.card : ℝ) = ∑ u, if u ∈ T then (1:ℝ) else 0 := by
  rw [sum_boole]
  simp

omit [Nonempty R] [Nonempty C] in
theorem volume_error (h : consistent M S) :
    |(∑ j, ((M j).card : ℝ)) - (Fintype.card (R × C) : ℝ) * S.card| ≤
      (Fintype.card C : ℝ) * defects M := by
  have e : (Fintype.card (R × C) : ℝ) * S.card =
      ∑ _ : R × C, (S.card : ℝ) := by simp
  rw [e, ← sum_sub_distrib, Fintype.sum_prod_type]
  simp_rw [cardinal, ← sum_sub_distrib]
  unfold defects damage
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm (f := fun u i => (Fintype.card C : ℝ) * (if mixed M u i then (1:ℝ) else 0))]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun j _ => ?_
  by_cases hm : mixed M u i
  · rw [ite_eq_left hm]
    split_ifs <;> norm_num
  · simp [hm, h u i j hm]

theorem repair (D : RowCuts G a cut) (hc : cut M < 128) :
    |mass M - ((chosen M).card : ℝ)| ≤ 0.00001 := by
  have he := volume_error (pinning D hc)
  have hd : defects M ≤ 64000 := by linarith [D.cycles M, D.nonneg M]
  have hr : defects M ≤ 0.00001 * Fintype.card R := by linarith [D.rows]
  have hj : (0:ℝ) < Fintype.card (R × C) := by exact_mod_cast Fintype.card_pos
  unfold mass
  have aux (z v d : ℝ) (h : 0 < d) : z/d-v = (z-d*v)/d := by field_simp
  rw [aux _ _ _ hj, abs_div, abs_of_pos hj, div_le_iff₀ hj]
  apply he.trans
  rw [Fintype.card_prod, Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (Fintype.card C))]

theorem blocks (D : RowCuts G a cut) : Blocks G a cut := by
  refine ⟨D.valid, D.whole, ?_⟩
  intro M _ _ hc hn
  have h := pinning D hc
  refine ⟨chosen M, repair D hc, ?_⟩
  linarith [D.cycles M, D.ports M _ h, costs_one h (hn _)]

end MapEquation.Rows
