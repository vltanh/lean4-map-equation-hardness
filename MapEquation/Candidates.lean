module

public import MapEquation.EntropyBounds
public import MapEquation.MetricRounding

/-! Apply the finite approximation estimate to the full two-level expression
with a different finite label alphabet at every scale. -/
@[expose] public noncomputable section
namespace MapEquation.Transport
open Grid Real Finset
variable {E I : Type} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]

structure Candidate (E : Type) [Fintype E] where
  V : Type
  [finite : Fintype V]
  [dec : DecidableEq V]
  lab : E → V
  μ : V → ℝ
  r : V → ℝ
  valid : Rates μ r
  mass : ∀ v, μ v = load lab v / size E

attribute [instance] Candidate.finite Candidate.dec

def Candidate.cut (P : Candidate E) := ∑ v, P.μ v * P.r v

def Candidate.cost (P : Candidate E) (d : E → ℝ) :=
  Grid.length (av fun e => log (size E / d e)) P.μ P.r

def limit (i : ℕ) : ℝ := 2 * 2^(2^i : ℕ)

theorem limit_log {i m : ℕ} (hi : i < m) : log (limit i) ≤ (2:ℝ)^m := by
  have hpow : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have h : (2:ℝ)^(i+1) ≤ 2^m := pow_le_pow_right₀ (by norm_num) hi
  rw [pow_succ] at h
  unfold limit
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith [log_two_lt_d9, mul_le_mul_of_nonneg_left
    (show log 2 ≤ 1 by linarith [log_two_lt_d9]) (by positivity : 0 ≤ (2:ℝ)^i)]

theorem rounding_constant (i : ℕ) :
    4*(1+log (2 * limit i)) ≤ 13 * (2:ℝ)^i := by
  unfold limit
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  have hpow : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  linarith [log_two_lt_d9,mul_le_mul_of_nonneg_left
    (show log 2 ≤ 0.7 by linarith [log_two_lt_d9]) (by positivity : 0 ≤ (2:ℝ)^i)]

/-- Only the partition statistics and metric rounding guarantee are required
for the output candidates. In particular this uses the uncentred map cost. -/
theorem flat_sublog (B : Certificate E I) (m : ℕ) (hm : 0 < m)
    (P : ℕ → Candidate E) (H : ℝ) (hH : log (size E) ≤ H)
    (hd : ∀ e, 0 < B.degree e)
    (room : (m:ℝ) * (2:ℝ)^m ≤ H)
    (cap : ∀ i < m, ∀ v, ∑ e with (P i).lab e = v, 1 / B.degree e ≤ limit i)
    (rounding : ∀ i < m, (P i).cut ≤ 4*(1+log (2 * limit i)) * tailAt (radius B) i) :
    ∃ i < m, (P i).cost B.degree ≤ (1414 * H / m) * av B.cost := by
  have hcut (i : ℕ) (hi : i < m) :
      (P i).cut ≤ 13 * ((2:ℝ)^i * tailAt (radius B) i) := by
    rw [← mul_assoc]
    have hp : 0 ≤ tailAt (radius B) i :=
      Grid.nonneg fun _ => by split <;> norm_num
    exact (rounding i hi).trans (mul_le_mul_of_nonneg_right (rounding_constant i) hp)
  have hc (i : ℕ) (hi : i < m) :
      (P i).cost B.degree ≤ (2:ℝ)^m + 4 + H * (P i).cut := by
    apply (flat_bound (P i).lab B.degree (P i).μ (P i).r (P i).valid
      (P i).mass hd (by unfold limit; positivity) (cap i hi) hH).trans
    exact add_le_add (add_le_add (limit_log hi) le_rfl) le_rfl
  have t := sublog B m hm (fun i => (P i).cut) (fun i => (P i).cost B.degree)
    13 H (by norm_num) room hcut hc
  norm_num at t
  exact t

end MapEquation.Transport
