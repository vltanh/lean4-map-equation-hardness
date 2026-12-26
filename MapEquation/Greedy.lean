module

public import MapEquation.WalkProgress

/-! The obstruction to irrevocable coarsening. In each incidence block
there is one port per external edge. Matched blocks have eight links.
Ordinary pairs in a vertex cloud have two links. -/
namespace MapEquation.Greedy
open Finset

theorem at_most_three {b k m : ℕ} (cap : m ≤ 2*b)
    (major : k*b < 2*m ∨ k = 0) (_hb : 0 < b) : k ≤ 3 := by
  by_contra! h
  have a := Nat.mul_le_mul_right b (show 4 ≤ k by omega)
  omega

/-- Even a triple with one matched pair cannot overspend. -/
theorem group_budget {s paired ordinary : ℕ} (hs : s ≤ 3)
    (matching : 2*paired ≤ s) (simple : 2*(paired+ordinary) ≤ s*(s-1)) :
    8*paired+2*ordinary ≤ 4*s := by
  have cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> norm_num at simple <;> omega

theorem tight_small_group {s paired ordinary retained : ℕ} (hs : s ≤ 2) (pos : 0 < s)
    (matching : 2*paired ≤ s) (simple : 2*(paired+ordinary) ≤ s*(s-1))
    (bound : retained ≤ 8*paired+2*ordinary) (tight : 4*s ≤ retained) :
    s = 2 ∧ paired = 1 ∧ ordinary = 0 := by
  have cases : s = 1 ∨ s = 2 := by omega
  rcases cases with rfl|rfl <;> norm_num at simple <;> omega

/-- If there is no strict majority then all ports may be charged. -/
theorem no_majority {J : Type} [Fintype J] (bd ports : J → ℕ) (internal : ℕ)
    (minority : ∀ j, 2*ports j ≤ bd j) (double : ∑ j, bd j = 2*internal) :
    ∑ j, ports j ≤ internal := by
  have h := sum_le_sum (s := univ) fun j _ => minority j
  rw [← mul_sum,double] at h
  omega

/-- For a majority, apply the minority bound once to its complement.
Every changed port pays only half an internal cut edge. -/
theorem strict_majority {lost internal bd : ℕ} (minority : 2*lost ≤ bd)
    (cut : bd ≤ internal) : 2*lost ≤ internal := minority.trans cut

variable {I J : Type} [Fintype I] [Fintype J]

/-- Double-count internal cuts saved and lost. missing is one for a block
with no strict majority, zero otherwise. retained excludes changed ports.
The nonnegative slack at every group and every block must vanish. -/
theorem rigid (missing loss debt : I → ℕ) (size retained : J → ℕ)
    (localCharge : ∀ i, debt i ≤ loss i)
    (discount : ∀ i, missing i = 0 → 2*debt i ≤ loss i)
    (group : ∀ j, retained j ≤ 4*size j)
    (count : (∑ j, size j)+(∑ i, missing i) = Fintype.card I)
    (competitive : 4*Fintype.card I + (∑ i, loss i) ≤
      (∑ j, retained j) + (∑ i, debt i)) :
    (∀ i, missing i = 0 ∧ loss i = 0) ∧ (∀ j, retained j = 4*size j) := by
  have b := sum_le_sum (s := univ) fun i _ => localCharge i
  have c := sum_le_sum (s := univ) fun j _ => group j
  rw [← mul_sum] at c
  have m : ∑ i, missing i = 0 := by omega
  have eq : ∑ j, retained j = ∑ j, 4*size j := by rw [← mul_sum]; omega
  have l : ∑ i, debt i = ∑ i, loss i := by omega
  have h (i : I) : missing i = 0 :=
    Nat.eq_zero_of_le_zero ((single_le_sum (f := missing) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans m.le)
  constructor
  · intro i
    have a := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => localCharge i)).mp l i (mem_univ i)
    have d := discount i (h i)
    exact ⟨h i,by omega⟩
  · exact fun j => (sum_eq_sum_iff_of_le (s := univ) (fun j _ => group j)).mp eq j (mem_univ j)

/-- The line graph's nontrivial normalized eigenvalue bound follows
from the incidence matrix identity for an r-regular base. -/
theorem line_gap {r g x : ℝ} (hr : 1 < r) (hg : 0 ≤ g) (base : x ≤ (1-g)*r) :
    (r+x-2)/(2*(r-1)) ≤ 1-g/2 := by
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The upper books of a hierarchy containing the matched pairs pay the
quotient cost scaled by the crossing fraction. -/
theorem locked_cost {q L Q a H c : ℝ} (hq : a ≤ q) (ha : 0 ≤ a)
    (large : 0 ≤ H-c) (quotient : H-c ≤ Q) (lift : q*Q ≤ L) :
    a*(H-c) ≤ L :=
  (mul_le_mul hq quotient large (ha.trans hq)).trans lift

/-- At a fixed threshold, at most three times the cap per internal
crossing edge can change under representative projection. -/
theorem projected_cut {k x y changed ext old : ℕ}
    (charge : changed ≤ k*x) (round : y ≤ ext+3*changed) (count : x+ext = old) :
    y ≤ (1+3*k)*old := by
  have b := Nat.mul_le_mul_left k (show x ≤ old by omega)
  rw [add_mul,one_mul,mul_assoc]
  omega

/-- For two available extensions with the respective structural estimates,
take the smaller. Here H = log n and t = log k in bits, T is the reference
mean log size. -/
theorem extension_bound {p H t k T X Y : ℝ} (ht : 0 < t) (hk : t ≤ k) (h1 : 1 ≤ k)
    (hh : t ≤ H) (hT : 1 ≤ T) (tail : p*t ≤ T)
    (project : X ≤ (1+3*k)*T+t) (restrict : Y ≤ T+p*H) :
    min X Y ≤ 5*min k (H/t)*T := by
  rcases le_total k (H/t) with h|h
  · rw [min_eq_left h]
    apply le_trans (min_le_left _ _) (project.trans _)
    nlinarith
  · rw [min_eq_right h]
    apply le_trans (min_le_right _ _) (restrict.trans _)
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right tail (ht.le.trans hh),
      mul_le_mul_of_nonneg_right hh (show 0 ≤ T by linarith),
      mul_nonneg (ht.le.trans hh) (show 0 ≤ T by linarith)]

/-- The joint deficit bound retains the tradeoff between missing
majorities, internal losses and deficits on the unmarked groups. -/
theorem joint_deficit {n m s a b u v r z : ℕ}
    (count : s + m = n) (minor : u ≤ a) (major : 2*v ≤ b)
    (budget : r ≤ 4*s) (compete : 4*n+a+b ≤ r+u+v+z) :
    8*m + b + 2*(4*s-r) ≤ 2*z ∧ m + 3*b + 2*(4*s-r) ≤ 6*z := by
  omega

/-- With additive slack z, at most z/4 blocks lack majorities, at most
2z internal edges are cut in majority blocks, and group deficits sum to
at most z. The discount applies to the aggregate of majority blocks. -/
theorem slack {n m s a b u v r z : ℕ}
    (count : s + m = n) (minor : u ≤ a) (major : 2*v ≤ b)
    (budget : r ≤ 4*s) (compete : 4*n+a+b ≤ r+u+v+z) :
    4*m ≤ z ∧ b ≤ 2*z ∧ 4*s-r ≤ z ∧ m + 3*b + 2*(4*s-r) ≤ 9*z := by
  have h := joint_deficit count minor major budget compete
  omega

/-- Passing to the induced subgraph on good pairs leaves a constant cut
fraction, provided that at most a small fraction of pairs is spoiled. -/
theorem survive {q r n z γ cut gone : ℝ}
    (hr : 0 ≤ r) (pairs : q = n*r/2) (full : γ/4*q ≤ cut)
    (loss : gone ≤ z*r) (few : z ≤ γ*n/16) :
    γ/8*q ≤ cut-gone := by
  rw [pairs] at full ⊢
  linarith only [full,loss,mul_le_mul_of_nonneg_right few hr]

/-- Intersect an exact k-partition with a threshold partition of a
reference hierarchy. Here h is the threshold log size and c the new
cut rate. No assumption of a polynomial algorithm for the exact cut. -/
theorem allow_slack {ε p T u c R : ℝ} (he : 0 < ε) (hp : 0 < p)
    (hT : 0 < T) (tail : u*(T/(ε*p)) ≤ T)
    (cut : c ≤ p+u) (cost : R ≤ T+p*(T/(ε*p))) :
    c ≤ (1+ε)*p ∧ R ≤ (1+1/ε)*T := by
  have h : u ≤ ε*p := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at tail
    exact le_of_mul_le_mul_right (by linarith) hT
  constructor
  · linarith
  · refine cost.trans (le_of_eq ?_)
    field_simp

end MapEquation.Greedy
