module

public import MapEquation.Trial

/-! Additive comparison on the same hierarchy using the mean number of books per vertex. -/
@[expose] public noncomputable section
namespace MapEquation.Hier
open Finset Real Grid

/-- A supporting line at mass divided by mean depth pays for the entropy of separation. -/
theorem depth_charge {m e d h : ℝ} (hm : 0 < m) (he : 0 ≤ e) (hd : 0 ≤ d) (hh : 0 < h) :
    d * log m - d * log h + d - m/h ≤ charge e d := by
  have ht := tangent (div_pos hm hh) hd
  rw [price, log_div hm.ne' hh.ne', f] at ht
  have hl : d * log d ≤ d * log (2*e+d) := by
    rcases hd.eq_or_lt with hz|hz
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (log_le_log hz (by linarith)) hz.le
  linarith only [ht, hl, book he hd]

variable {U T P : Type*} [Fintype U] [Nonempty U] [DecidableEq U] [Fintype P] [Nonempty P]
  [Fintype T] [DecidableEq T]

omit [DecidableEq T] in
/-- The sum of book masses is the mean path length, counting the root. -/
theorem mean_depth (B : Tree U T) :
    (∑ v, massOf B v) =
      av (fun x => ((univ.filter fun v => x ∈ B.block v).card : ℝ)) := by
  simp_rw [massOf, vol_av]
  rw [sum_av]
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- Any upper bound on mean depth suffices for both sides. -/
theorem depth_compare (G : Regular U P) (B : Tree U T) {h : ℝ}
    (bound : ∑ v, massOf B v ≤ h) :
    structural G B - log h ≤ mapCost G B ∧
    mapCost G B ≤ structural G B + 2 * log 2 * (h-1) := by
  have hx := sum_le_sum (s := univ) fun v _ => split_le G B v
  rw [sum_add_distrib, split_total] at hx
  have he (v : T) : 0 ≤ exitOf G B v := Grid.nonneg fun _ => by split <;> norm_num
  have hh : 0 < h := by linarith [sum_nonneg (s := univ) fun v _ => he v]
  have hd (v : T) : 0 ≤ splitMass G B v := Grid.nonneg fun _ => by split <;> norm_num
  have a := sum_le_sum (s := univ) fun v _ =>
    depth_charge (vol_pos _ (B.nonempty v)) (he v) (hd v) hh
  change (∑ v, (splitMass G B v * log (massOf B v) - splitMass G B v * log h +
    splitMass G B v - massOf B v / h)) ≤ _ at a
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul, show (∑ v, massOf B v / h) = (∑ v, massOf B v) / h by simp_rw [div_eq_mul_inv, ← sum_mul],
    split_total, split_law G B (fun v => log (massOf B v))] at a
  constructor
  · unfold structural mapCost
    linarith only [a, (div_le_one hh).mpr bound]
  · obtain ⟨r,hr⟩ := root_exists B
    have hm : massOf B r = 1 := by
      rw [massOf, hr, volume, card_univ]
      exact div_self (size_pos U).ne'
    have hW : (∑ v, if v = r then 0 else 2*exitOf G B v + splitMass G B v) ≤
        ∑ v, (2*massOf B v - if v = r then 2 else 0) := by
      apply sum_le_sum
      intro v _
      by_cases hv : v = r
      · simp [hv,hm]
      simp only [ite_eq_right hv, sub_zero]
      linarith [split_le G B v, hd v]
    rw [sum_sub_distrib, ← mul_sum] at hW
    simp only [sum_ite_eq', mem_univ, ite_true] at hW
    have ha := hW.trans (show 2*(∑ v, massOf B v) - 2 ≤ 2*(h-1) by linarith)
    linarith only [trial_bound G B hr, mul_le_mul_of_nonneg_left ha
      (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end MapEquation.Hier
