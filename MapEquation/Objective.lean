import MapEquation.Separation

noncomputable section
namespace MapEquation
open Real Finset

theorem f_mul (x y : ℝ) : f (x*y) = y * f x + x * f y := by
  by_cases hx : x = 0
  · simp [hx, f]
  by_cases hy : y = 0
  · simp [hy, f]
  unfold f
  rw [log_mul hx hy]
  ring

theorem expand_local (x r : ℝ) :
    f (x+x*r) - 2 * f (x*r) = x * localTerm x r := by
  rw [show x+x*r = x*(1+r) by ring, f_mul, f_mul x r]
  unfold localTerm h f
  ring

variable {ι : Type*} (P : Finset ι) (x r : ι → ℝ)

/-- The expanded two-level map equation, in nats, with node entropy H.
p is the module visit mass, c is the exit mass. -/
def expanded (H : ℝ) (p c : ι → ℝ) :=
  H + f (∑ i ∈ P, c i) + ∑ i ∈ P, (f (p i + c i) - 2 * f (c i))

def exits := ∑ i ∈ P, x i * r i

def score := f (exits P x r) + ∑ i ∈ P, x i * localTerm (x i) (r i)

theorem normalize (H n : ℝ) (hn : 0 < n) (hs : ∑ i ∈ P, x i = n) :
    expanded P H (fun i => x i / n) (fun i => x i * r i / n) =
      H - log n + score P x r / n := by
  have hd (z : ℝ) : f (z / n) = f z / n - z / n * log n := by
    rw [div_eq_mul_inv, f_mul, div_eq_mul_inv]
    unfold f
    rw [log_inv]
    ring
  have hh (i : ι) :
      f (x i / n + x i * r i / n) - 2 * f (x i * r i / n) =
      (x i * localTerm (x i) (r i)) / n - (x i - x i * r i) / n * log n := by
    rw [← add_div, hd, hd, ← expand_local]
    ring
  have sum_div (g : ι → ℝ) : (∑ i ∈ P, g i) / n = ∑ i ∈ P, g i / n := by
    simp_rw [div_eq_mul_inv, sum_mul]
  unfold expanded score exits
  simp_rw [hh]
  rw [← sum_div, hd, sum_sub_distrib, ← sum_div, ← sum_mul, ← sum_div,
    sum_sub_distrib, hs, sub_div, div_self hn.ne']
  ring

/- The total visit mass contained in canonical modules. -/
open scoped Classical in
def covered (good : ι → Prop) := ∑ i ∈ P, if good i then x i else 0

/-- The hypotheses are about volumes, cuts and rounded sets, not optima. -/
structure Certificate (good : ι → Prop) (a n : ℝ) : Prop where
  total : ∑ i ∈ P, x i = n
  positive : ∀ i ∈ P, 0 < x i
  prob : ∀ i ∈ P, 0 ≤ r i ∧ r i ≤ 1
  exactPath : ∀ i ∈ P, good i → x i = 3 ∧ r i = 5 / (3*a)
  round : ∀ i ∈ P, x i < 32 → a*x i*r i < 128 →
    Nonempty (Round (x i) (a*x i*r i) (good i))

def target (a n : ℝ) := n * (5 / (3*a))
def benchmark (a n : ℝ) := n * ideal a (target a n) - target a n

variable {P x r} {a n : ℝ} {good : ι → Prop}

theorem stability (t : Tune a (target a n)) (c : Certificate P x r good a n) :
    benchmark a n + 0.0001 * (n - covered P x good) ≤ score P x r := by
  classical
  let q := target a n
  have hz : 0 ≤ exits P x r :=
    sum_nonneg fun i hi => mul_nonneg (c.positive i hi).le (c.prob i hi).1
  have ht := tangent t.pos hz
  have hsum : (∑ i ∈ P, (x i * ideal a q +
      0.0001 * (x i - if good i then x i else 0))) ≤
      ∑ i ∈ P, (x i * localTerm (x i) (r i) + price q * (x i * r i)) := by
    refine sum_le_sum fun i hi => ?_
    by_cases hg : good i
    · obtain ⟨h1,h2⟩ := c.exactPath i hi hg
      rw [if_pos hg, h1, h2]
      unfold ideal charge
      exact le_of_eq (by ring)
    · rw [if_neg hg]
      have h := separation t (c.positive i hi) (c.prob i hi).1 (c.prob i hi).2
        rfl (c.round i hi) hg
      change ideal a q + 0.0001 ≤ charge q (x i) (r i) at h
      unfold charge at h
      linarith [mul_le_mul_of_nonneg_left h (c.positive i hi).le]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum,
      sum_sub_distrib, c.total] at hsum
  unfold benchmark covered score
  unfold exits at ht ⊢
  dsimp [q] at hsum
  linarith

theorem completeness (c : Certificate P x r good a n) (h : ∀ i ∈ P, good i) :
    score P x r = benchmark a n := by
  have he : exits P x r = target a n := by
    unfold exits target
    rw [← c.total, sum_mul]
    exact sum_congr rfl fun i hi => by rw [(c.exactPath i hi (h i hi)).2]
  have hs : (∑ i ∈ P, x i * localTerm (x i) (r i)) =
      n * localTerm 3 (5 / (3*a)) := by
    rw [← c.total, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h1,h2⟩ := c.exactPath i hi (h i hi)
    rw [h1,h2]
  unfold score
  rw [he, hs]
  unfold benchmark ideal charge price target f
  ring

theorem equality_iff (t : Tune a (target a n)) (c : Certificate P x r good a n) :
    score P x r ≤ benchmark a n ↔ ∀ i ∈ P, good i := by
  classical
  refine ⟨fun hs i hi => ?_, fun h => (completeness c h).le⟩
  by_contra h
  have ht : covered P x good < n := by
    rw [← c.total]
    refine sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩
    · split_ifs
      · exact le_rfl
      · exact (c.positive j hj).le
    · simpa [h] using c.positive i hi
  linarith [stability t c]

theorem gap (t : Tune a (target a n)) (c : Certificate P x r good a n)
    (hn : 0 < n) (H δ : ℝ) (hp : covered P x good ≤ (1 - δ) * n) :
    H - log n + benchmark a n / n + 0.0001 * δ ≤
      expanded P H (fun i => x i / n) (fun i => x i * r i / n) := by
  rw [normalize P x r H n hn c.total, add_assoc, add_le_add_iff_left,
    ← le_sub_iff_add_le', ← sub_div, le_div_iff₀ hn]
  linarith [stability t c]

end MapEquation
