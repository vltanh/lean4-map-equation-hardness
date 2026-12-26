module

public import MapEquation.Codebooks
public import MapEquation.FlatEmbedding

/-! The reverse comparison for any fixed tree, with a penalty proportional
to the total exit mass. No expansion hypothesis is used here. -/
@[expose] public noncomputable section
namespace MapEquation.Hier
open Real Finset Grid
set_option linter.unusedSectionVars false

theorem charge_upper {m e d : ℝ} (hm : 0 < m) (he : 0 ≤ e) (hd : 0 ≤ d) (hu : e+d ≤ m) :
    charge e d ≤ d*log m + (1+log 2)*d + 2*log 2*e := by
  rcases he.eq_or_lt with hz|hz
  · rw [← hz] at hu ⊢
    rw [zero_add] at hu
    rcases hd.eq_or_lt with ht|ht
    · simp [charge,f,← ht]
    have hlog := log_le_log ht hu
    simp only [charge, f, mul_zero, zero_add, zero_mul, sub_zero, add_zero]
    nlinarith [log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  have hW : 0 < 2*e+d := by linarith
  have hs := log_le_log hW (show 2*e+d ≤ 2*m by linarith)
  rw [log_mul (by norm_num) hm.ne'] at hs
  have h := log_le_sub_one_of_pos (div_pos hW (show 0 < 2*e by positivity))
  rw [log_div hW.ne' (by positivity), log_mul (by norm_num) hz.ne'] at h
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*e by positivity)
  rw [mul_sub (2*e) (_ / _), mul_div_cancel₀ _ (by positivity)] at ht
  unfold charge f
  linarith only [ht,mul_le_mul_of_nonneg_left hs hd]

variable {U T P : Type*} [Fintype U] [Nonempty U] [DecidableEq U] [Fintype P] [Nonempty P]
  [Fintype T] [DecidableEq T]

theorem split_le (G : Regular U P) (B : Tree U T) (v : T) :
    exitOf G B v + splitMass G B v ≤ massOf B v := by
  unfold exitOf flow splitMass massOf
  rw [vol_av, ← av_add, prod_av]
  apply Grid.mono; intro x
  apply le_trans _ (Grid.const (X := P) _).le
  apply Grid.mono; intro i
  dsimp only [atBook]
  by_cases h : B.join x (G.nbr x i) = v
  · have hx : x ∈ B.block v := h ▸ B.left x (G.nbr x i)
    have hy : G.nbr x i ∈ B.block v := h ▸ B.right x (G.nbr x i)
    simp [h,hx,hy]
  · by_cases hx : x ∈ B.block v <;> by_cases hy : G.nbr x i ∈ B.block v <;> simp [h,hx,hy]

theorem structural_upper (G : Regular U P) (B : Tree U T) :
    mapCost G B ≤ structural G B + (1+log 2) + 2*log 2 * ∑ v, exitOf G B v := by
  have hh (v : T) := charge_upper (m := massOf B v) (vol_pos _ (B.nonempty v))
    (e := exitOf G B v) (d := splitMass G B v)
    (Grid.nonneg fun _ => by split <;> norm_num) (Grid.nonneg fun _ => by split <;> norm_num)
    (split_le G B v)
  have h := sum_le_sum (s := univ) fun v _ => hh v
  rw [sum_add_distrib, sum_add_distrib, split_law G B (fun v => log (massOf B v)),
    ← mul_sum, split_total, ← mul_sum] at h
  unfold structural mapCost
  linarith

end MapEquation.Hier
