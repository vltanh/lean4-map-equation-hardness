import MapEquation.Refinement

/-! At one removal compare the selected set with all the sweep candidates.
Reference parts are the nonempty intersections with the remaining graph.
Their total boundary, rather than the final separator guarantee, is input. -/
noncomputable section
namespace MapEquation.Walk
open Finset Real
open scoped Classical

theorem time_window {p k : ℝ} (hp : 0 < p) (small : p ≤ 1) (hk : 2 ≤ k) :
    ∃ j : ℕ, log k ≤ ((2^j:ℕ):ℝ)*p ∧ ((2^j:ℕ):ℝ)*p ≤ 2*log k := by
  have h : ∃ j : ℕ, log k ≤ (2:ℝ)^j*p := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (log k / p) (by norm_num : (1:ℝ) < 2)
    exact ⟨j,(div_le_iff₀ hp).mp hj.le⟩
  refine ⟨Nat.find h,?_⟩
  push_cast
  refine ⟨Nat.find_spec h,?_⟩
  cases a : Nat.find h with
  | zero =>
    rw [pow_zero,one_mul]
    linarith [log_le_log (by norm_num) hk,log_two_gt_d9]
  | succ t =>
    have b := Nat.find_min h (show t < Nat.find h by omega)
    rw [pow_succ]
    linarith

variable {V : Type} [Fintype V] (Q : Chain V)

def phi (A : Finset V) := boundary Q A / A.card

theorem boundary_range (A : Finset V) : 0 ≤ boundary Q A ∧ boundary Q A ≤ A.card := by
  have b (v : V) : 0 ≤ 1 - mark A v ∧ 1 - mark A v ≤ 1 := by
    unfold mark
    split <;> norm_num
  refine ⟨sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (Q.pos i j) (b j).1,?_⟩
  have h : (A.card:ℝ) = ∑ _i ∈ A, (1:ℝ) := by simp
  rw [h]
  refine sum_le_sum fun i _ => ?_
  apply le_trans _ (Q.row i).le
  exact sum_le_sum fun j _ => mul_le_of_le_one_right (Q.pos i j) (b j).2

theorem phi_range {A : Finset V} (ha : A.Nonempty) : 0 ≤ phi Q A ∧ phi Q A ≤ 1 := by
  have a : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  exact ⟨div_nonneg (boundary_range Q A).1 a.le,(div_le_one a).mpr (boundary_range Q A).2⟩

/-- The chain on each remaining set is uniformly stationary. The selected
conductance is zero when a small zero-boundary part is available. The search
covers all nonempty positive sweeps through the specified time horizon. -/
structure Removal (k p r s b : ℝ) where
  State : Type
  [finite : Fintype State]
  chain : Chain State
  parts : Finset (Finset State)
  present : parts.Nonempty
  live : ∀ A ∈ parts, A.Nonempty
  cap : ∀ A ∈ parts, (A.card:ℝ) ≤ k
  budget : (∑ A ∈ parts, boundary chain A) ≤ (p/r) * ∑ A ∈ parts, (A.card:ℝ)
  residual : 0 < r ∧ 0 ≤ s ∧ s ≤ r
  chosen : Finset State
  nonempty : chosen.Nonempty
  bounded : (chosen.card:ℝ) ≤ 4*k^5
  charge : b = 2*(r-s)*phi chain chosen
  zero : ∀ A ∈ parts, boundary chain A = 0 → phi chain chosen = 0
  horizon : ℕ
  enough : ∀ A ∈ parts, 0 < phi chain A → 2*log k ≤ horizon * phi chain A
  best : ∀ x : State, ∀ t < horizon, ∀ u : ℝ, 0 ≤ u →
    let S := upper ((lazyStep chain)^[t] (point x)) u
    S.Nonempty → (S.card:ℝ) ≤ 4*k^5 → phi chain chosen ≤ phi chain S

attribute [instance] Removal.finite

/-- A positive boundary carries at least one edge of weight 1/d.
The estimate also covers states with missing edges replaced by loops. -/
theorem regular_time {k d : ℝ} (hk : 2 ≤ k) (hd : 0 < d)
    {h : ℕ} (time : 2*d*k*log k ≤ h)
    {A : Finset V} (ha : A.Nonempty) (cap : A.card ≤ k) (edge : 1/d ≤ boundary Q A) :
    2*log k ≤ h * phi Q A := by
  have hc : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hl : 0 ≤ log k := log_nonneg (by linarith)
  unfold phi
  rw [← mul_div_assoc,le_div_iff₀ hc]
  have ht : 2*log k*k ≤ h*(1/d) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hd]
    linarith only [time]
  exact (mul_le_mul_of_nonneg_left cap (by positivity)).trans
    (ht.trans (mul_le_mul_of_nonneg_left edge (Nat.cast_nonneg h)))

theorem cubic_time {k : ℝ} (hk : 2 ≤ k) {h : ℕ} (time : 6*k*log k ≤ h)
    {A : Finset V} (ha : A.Nonempty) (cap : A.card ≤ k) (edge : 1/3 ≤ boundary Q A) :
    2*log k ≤ h * phi Q A := by
  apply regular_time Q hk (by norm_num : (0:ℝ) < 3) _ ha cap edge
  linarith only [time]

theorem removal_bound {k p r s b : ℝ} (D : Removal k p r s b) (hk : 2 ≤ k) :
    b ≤ 14*(r-s)*√(p/r) := by
  have budget := D.budget
  rw [mul_sum] at budget
  obtain ⟨A,hA,hcut⟩ := exists_le_of_sum_le D.present budget
  have hs := D.live A hA
  have hc : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hp : phi D.chain A ≤ p/r := (div_le_iff₀ hc).mpr hcut
  have chosen : phi D.chain D.chosen ≤ 7*√(p/r) := by
    have a := phi_range D.chain hs
    rcases a.1.eq_or_lt with hz|pos
    · have e : boundary D.chain A = 0 := by
        have hh := (div_eq_zero_iff.mp hz.symm).resolve_right hc.ne'
        exact hh
      rw [D.zero A hA e]
      positivity
    obtain ⟨j,lo,hi⟩ := time_window pos a.2 hk
    have small : boundary D.chain A ≤ phi D.chain A * A.card :=
      (div_le_iff₀ hc).mp le_rfl
    obtain ⟨x,_,t,ht,u,hu,ne,sz,pr⟩ :=
      walk_cut D.chain A hs pos a.2 (by linarith : 0 < k) (D.cap A hA) small j lo hi
    have stop : (2^j:ℕ) ≤ D.horizon := by
      have b' := le_of_mul_le_mul_right (hi.trans (D.enough A hA pos)) pos
      exact_mod_cast b'
    refine (D.best x t (ht.trans_le stop) u hu ne sz).trans ?_
    exact ((div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ne) : 0 < (_:ℝ))).mpr pr).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hp) (by norm_num))
  rw [D.charge]
  linarith only [mul_le_mul_of_nonneg_left chosen (sub_nonneg.mpr D.residual.2.2)]

/-- The sum of the charges is the actual fraction of cut edges. -/
structure Run (k p c : ℝ) where
  count : ℕ
  r : ℕ → ℝ
  b : ℕ → ℝ
  start : r 0 = 1
  step : ∀ j < count, Removal k p (r j) (r (j+1)) (b j)
  account : c = ∑ j ∈ range count, b j

theorem run_bound {k p c : ℝ} (D : Run k p c) (hk : 2 ≤ k) : c ≤ 28*√p := by
  rw [D.account]
  apply peel D.r D.b p D.count D.start
  intro j hj
  have a := (D.step j hj).residual
  exact ⟨a.1,a.2.1,a.2.2,removal_bound (D.step j hj) hk⟩

end MapEquation.Walk
