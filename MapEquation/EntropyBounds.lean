module

public import MapEquation.Scales

/-! Conditional Kraft estimates and the two-level candidate bound, for
arbitrary vertex degrees. Each sample is one oriented edge. -/
@[expose] public noncomputable section
namespace MapEquation.Transport
open Real Finset Grid

variable {E V : Type*} [Fintype E] [Nonempty E] [Fintype V] [DecidableEq V]

theorem conditional_kraft (src : E → V) (degree cost : E → ℝ)
    (stationary : av (fun e => log (degree e)) = av (fun e => log (load src (src e))))
    (kraft : ∀ x, ∑ e with src e = x, exp (-cost e) ≤ 1) :
    av (fun e => log (degree e)) ≤ av cost := by
  rw [stationary]
  let p (e : E) := load src (src e) * exp (-cost e)
  have hp (e) : 0 < p e := mul_pos (load_pos src e) (exp_pos _)
  have h : av p ≤ 1 := by
    unfold av
    rw [div_le_iff₀ (size_pos _), one_mul]
    have he : (size E) = ∑ _e : E, (1:ℝ) := by simp [size]
    rw [he, ← sum_fiberwise univ src p, ← sum_fiberwise univ src (fun _ => (1:ℝ))]
    refine sum_le_sum fun x _ => ?_
    calc
      _ = load src x * (∑ e with src e = x, exp (-cost e)) := by
        rw [mul_sum]
        exact sum_congr rfl fun e he' => by unfold p; rw [(mem_filter.mp he').2]
      _ ≤ load src x := mul_le_of_le_one_right (by unfold load; positivity) (kraft x)
      _ = _ := by simp [load]
  have hl := log_average p hp zero_lt_one h
  have he (e) : log (p e) = log (load src (src e)) - cost e := by
    unfold p
    rw [log_mul (load_pos src e).ne' (exp_pos _).ne', log_exp, sub_eq_add_neg]
  simp_rw [he] at hl
  rw [av_sub,log_one] at hl
  exact sub_nonpos.mp hl

theorem terminal_bound (deg use cost : E → ℝ) (hd : ∀ e, 0 < deg e)
    (hw : ∀ e, 2*deg e ≤ use e)
    (h : ∀ e, log (use e) - log (deg e) ≤ cost e) :
    log 2 ≤ av cost := by
  rw [← Grid.const (X := E) (log 2)]
  refine Grid.mono fun e => ?_
  have b := log_le_log (mul_pos (by norm_num) (hd e)) (hw e)
  rw [log_mul (by norm_num) (hd e).ne'] at b
  linarith [h e]

/-- In a cell of at most u vertices each vertex contributes exactly one
unit to the sum of reciprocal degrees over its directed incidences. -/
theorem flat_bound (lab : E → V) (deg : E → ℝ) (μ r : V → ℝ)
    (rates : Rates μ r) (mass : ∀ v, μ v = load lab v / size E)
    (hd : ∀ e, 0 < deg e) {u H : ℝ} (hu : 0 < u)
    (cap : ∀ v, ∑ e with lab e = v, 1 / deg e ≤ u)
    (scaleH : log (size E) ≤ H) :
    Grid.length (av (fun e => log (size E / deg e))) μ r ≤
      log u + 4 + H * ∑ v, μ v * r v := by
  let x (e : E) := load lab (lab e) / deg e
  have hx (e) : 0 < x e := div_pos (load_pos lab e) (hd e)
  have hmean : av x ≤ u := by
    unfold av
    rw [div_le_iff₀ (size_pos _),mul_comm]
    have he : size E = ∑ _e : E, (1:ℝ) := by simp [size]
    rw [he, ← sum_fiberwise univ lab x, ← sum_fiberwise univ lab (fun _ => (1:ℝ)), sum_mul]
    refine sum_le_sum fun v _ => ?_
    calc
      _ = load lab v * ∑ e with lab e = v, 1/deg e := by
        rw [mul_sum]
        exact sum_congr rfl fun e he' => by
          unfold x; rw [(mem_filter.mp he').2,mul_one_div]
      _ ≤ load lab v * u := mul_le_mul_of_nonneg_left (cap v) (by unfold load; positivity)
      _ = _ := by simp [load]
  have hc := log_average x hx hu hmean
  let g e := log (size E / deg e)
  have eq (e) : log (x e) = g e + log (μ (lab e)) := by
    dsimp [x,g]
    rw [mass,log_div (load_pos lab e).ne' (hd e).ne',
      log_div (size_pos E).ne' (hd e).ne',log_div (load_pos lab e).ne' (size_pos E).ne']
    ring
  simp_rw [eq] at hc
  have he : av (fun e => log (μ (lab e))) = ∑ v, μ v * log (μ v) := by
    unfold av
    rw [← sum_fiberwise univ lab (fun e => log (μ (lab e)))]
    simp only [div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun v _ => ?_
    have hf : (∑ e with lab e = v, log (μ (lab e))) = load lab v * log (μ v) := by
      calc
        _ = ∑ _e ∈ univ.filter (fun e => lab e = v), log (μ v) :=
          sum_congr rfl fun e hh => by rw [(mem_filter.mp hh).2]
        _ = _ := by simp [load]
    rw [← sum_mul,hf,mass v]
    ring
  rw [av_add,he] at hc
  have ht (v) : μ v * log (μ v) * (-1) ≤ μ v * (1-r v) * (-log (μ v)) + H*(μ v*r v) := by
    have hm : 1 ≤ load lab v := by
      have hp := rates.pos v
      rw [mass] at hp
      have hb : 0 < load lab v := by
        rw [lt_div_iff₀ (size_pos E), zero_mul] at hp
        exact hp
      unfold load at hb ⊢
      exact_mod_cast (show 1 ≤ (univ.filter fun e => lab e = v).card from Nat.cast_pos.mp hb)
    have hl : -log (μ v) ≤ H := by
      rw [mass,log_div (by linarith : load lab v ≠ 0) (size_pos E).ne']
      linarith [log_nonneg hm]
    linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg (rates.pos v).le (rates.unit v).1)]
  have b := sum_le_sum (s := univ) fun v _ => ht v
  rw [← sum_mul,sum_add_distrib,← mul_sum] at b
  apply (code_bounds (av g) rates).2.trans
  unfold retained
  linarith only [hc,b]

end MapEquation.Transport
