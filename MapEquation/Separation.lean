module

public import MapEquation.Analytic

@[expose] public noncomputable section
namespace MapEquation
open Real

/-- Sizes are measured in blocks, cuts in bundles of 1000 unit edges.
The four cases arise by rounding modules with cut less than 128. -/
inductive Bad (x b : ℝ) : Prop
  | costly (hb : 128 ≤ b)
  | zero (hx : x ≤ 0.00001) (hb : 0.001 ≤ b)
  | one (hx : x ≤ 1.00001) (hb : 3 ≤ b)
  | two (hx : x ≤ 2.00001) (hb : 3.998 ≤ b)
  | three (hx : x ≤ 3.00001) (hb : 5.001 ≤ b)
  | many (s : ℝ) (hs : 4 ≤ s) (hx : x ≤ s + 0.00001) (hb : 0.969*s + 2 ≤ b)

/-- Each inequality uses one supporting line for x log x. -/
theorem bad_support {x b : ℝ} (hx : 0 < x) (hu : x ≤ 32) (hb : Bad x b) :
    x * 3.2657 ≤ x * log x + 1.30 * b := by
  have h₁ := log_support hx (by norm_num : (0:ℝ) < 1)
  rw [log_one] at h₁
  cases hb with
  | costly => linarith
  | zero =>
    have hl := log_support hx (by norm_num : (0:ℝ) < ((2:ℝ)^16)⁻¹)
    rw [log_inv, log_pow, show ((2:ℝ)^16)⁻¹ = 1 / 65536 by norm_num] at hl
    norm_num at hl
    linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le hx.le]
  | one => linarith
  | two =>
    linarith [log_support hx (by norm_num : (0:ℝ) < 2),
      mul_le_mul_of_nonneg_left log_two_gt_d9.le hx.le]
  | three =>
    linarith [log_support hx (by norm_num : (0:ℝ) < 3),
      mul_le_mul_of_nonneg_left log_three_bounds.1.le hx.le]
  | many =>
    have hl := log_support hx (by norm_num : (0:ℝ) < 4)
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow] at hl
    norm_num at hl
    linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le hx.le]

/-- Data obtained after rounding. 'e' counts strong edges, 'w' counts weak edges.
A path in a single copy cannot contain a weak edge. -/
structure Round (x b : ℝ) (good : Prop) where
  s : ℕ
  e : ℕ
  w : ℝ
  lower : (s:ℝ) - 0.00001 ≤ x
  upper : x ≤ (s:ℝ) + 0.00001
  forest : 0 < s → e + 1 ≤ s
  thin : 2*w ≤ (s:ℝ) * ((s:ℝ) - 1)
  pure : s = 3 → e = 2 → w = 0
  boundary : 3*(s:ℝ) - 2*(e:ℝ) - 0.002*w ≤ b
  empty : s = 0 → 0.001 ≤ b
  split : s = 3 → e = 2 → ¬good → 5.001 ≤ b

theorem rounded_bad {x b : ℝ} {good : Prop} (d : Round x b good)
    (hu : x ≤ 32) (hg : ¬good) : Bad x b := by
  have hs : (d.s:ℝ) ≤ 32 := by
    have h : (d.s:ℝ) < 33 := by linarith [d.lower]
    have h' : d.s < 33 := by exact_mod_cast h
    exact_mod_cast (show d.s ≤ 32 by omega)
  by_cases hz : d.s = 0
  · apply Bad.zero _ (d.empty hz)
    simpa [hz] using d.upper
  have he : (d.e:ℝ) + 1 ≤ d.s := by exact_mod_cast d.forest (by omega)
  have hc := d.boundary
  have hw := d.thin
  have hx := d.upper
  by_cases h1 : d.s = 1
  · rw [h1] at he hc hw hx
    norm_num at he hc hw hx
    rw [he, Nat.cast_zero] at hc
    exact .one (by linarith) (by linarith)
  by_cases h2 : d.s = 2
  · rw [h2] at he hc hw hx
    norm_num at he hc hw hx
    exact .two (by linarith) (by linarith)
  by_cases h3 : d.s = 3
  · rw [h3] at he hc hw hx
    norm_num at he hc hw hx
    apply Bad.three (by linarith)
    by_cases hp : d.e = 2
    · exact d.split h3 hp hg
    have he' : (d.e:ℝ) ≤ 1 := by
      have hh := d.forest (by omega)
      exact_mod_cast (show d.e ≤ 1 by omega)
    linarith
  have h4 : (4:ℝ) ≤ d.s := by exact_mod_cast (show 4 ≤ d.s by omega)
  apply Bad.many _ h4 hx
  linarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ (d.s:ℝ))]

/-- A noncanonical module pays at least 0.0003 nats per unit mass above
the intended charge. Large modules and large cuts need no rounding. -/
theorem separation {a q x b r : ℝ} {good : Prop} (t : Tune a q)
    (hx : 0 < x) (hr : 0 ≤ r) (hv : r ≤ 1) (hb : b = a*x*r)
    (round : x < 32 → b < 128 → Nonempty (Round x b good)) (hg : ¬good) :
    ideal a q + 0.0003 ≤ charge q x r := by
  rcases le_or_gt 32 x with hl|hl
  · linarith [large t hl hr hv, ideal_upper t]
  have hbad : Bad x b := by
    rcases le_or_gt 128 b with hc|hc
    · exact .costly hc
    exact rounded_bad (round hl hc).some hl.le hg
  have h := (bad_support hx hl.le hbad).trans (small t hx hl.le hr hv hb)
  linarith [(le_of_mul_le_mul_left h hx), ideal_upper t]

end MapEquation
