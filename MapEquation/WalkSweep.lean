module

public import MapEquation.WalkSeed

@[expose] public noncomputable section
namespace MapEquation.Walk
open Finset Real
open scoped Classical

variable {V : Type} [Fintype V] (G : Chain V)

theorem variation_mark (s : Finset V) : variation G (mark s) = 2*boundary G s := by
  let h (i j : V) := G.a i j * (mark s i * (1-mark s j))
  have b : ∑ i, ∑ j, h i j = boundary G s := by
    rw [boundary,← Finset.sum_filter_of_ne (s := univ) (p := fun i => i ∈ s)
      (f := fun i => ∑ j, h i j) (by
        intro i _ hn
        by_contra hi
        simp [h,mark,hi] at hn)]
    simp only [filter_mem_eq_inter,univ_inter]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j _ => by simp [h,mark,hi]
  rw [two_mul,← b]
  conv_rhs => arg 2; rw [sum_comm]
  simp only [variation,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold h
  rw [G.sym j i]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [mark,hi,hj]

def clip (z : V → ℝ) (t : ℝ) (i : V) := max (z i - t) 0

/-- Coarea for a finite chain, splitting off the lowest remaining layer. -/
theorem coarea (z : V → ℝ) (a : ℝ)
    (noCut : ∀ t : ℝ, 0 ≤ t → a*(upper z t).card ≤ boundary G (upper z t))
    (t : ℝ) (ht : 0 ≤ t) :
    2*a*∑ i, clip z t i ≤ variation G (clip z t) := by
  suffices aux : ∀ n : ℕ, ∀ u : ℝ, 0 ≤ u → (upper z u).card ≤ n →
      2*a*∑ i, clip z u i ≤ variation G (clip z u) from aux _ t ht le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu hn
    by_cases he : (upper z u).Nonempty
    · obtain ⟨x,hx,hmin⟩ := exists_min_image (upper z u) z he
      have ux : u < z x := (mem_filter.mp hx).2
      have sub : upper z (z x) ⊂ upper z u := by
        refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,ux.trans (mem_filter.mp hi).2⟩,
          fun h => (lt_irrefl _ (mem_filter.mp (h hx)).2)⟩
      have ih' := ih _ (lt_of_lt_of_le (card_lt_card sub) hn) _ (hu.trans ux.le) le_rfl
      have layer (i : V) : clip z u i = clip z (z x) i + (z x-u)*mark (upper z u) i := by
        by_cases hi : i ∈ upper z u
        · have ui := (mem_filter.mp hi).2
          have xi := hmin i hi
          simp only [clip,mark,ite_eq_left hi,max_eq_left (sub_nonneg.mpr ui.le),
            max_eq_left (sub_nonneg.mpr xi)]
          linarith
        · have ui : z i ≤ u := le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
          simp [clip,mark,hi,max_eq_right (sub_nonpos.mpr ui),
            max_eq_right (sub_nonpos.mpr (ui.trans ux.le))]
      have mass : ∑ i, clip z u i = (∑ i, clip z (z x) i) + (z x-u)*(upper z u).card := by
        simp_rw [layer]
        rw [sum_add_distrib,← mul_sum]
        simp [mark]
      have eq : variation G (clip z u) = variation G (clip z (z x)) +
          (z x-u)*variation G (mark (upper z u)) := by
        simp only [variation,mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [layer i,layer j,mul_left_comm (z x-u),← mul_add]
        congr 1
        by_cases hi : i ∈ upper z u <;> by_cases hj : j ∈ upper z u
        · simp [mark,hi,hj]
        · have zj : z j ≤ u := le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
          have nj : clip z (z x) j = 0 := max_eq_right (sub_nonpos.mpr (zj.trans ux.le))
          have ni : 0 ≤ clip z (z x) i := le_max_right _ _
          simp [mark,hi,hj,nj,abs_of_nonneg ni,abs_of_nonneg (add_nonneg ni (sub_nonneg.mpr ux.le))]
        · have zi : z i ≤ u := le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
          have ni : clip z (z x) i = 0 := max_eq_right (sub_nonpos.mpr (zi.trans ux.le))
          have nj : 0 ≤ clip z (z x) j := le_max_right _ _
          simp [mark,hi,hj,ni,abs_of_nonneg nj]
          rw [abs_of_nonpos (by linarith : u-z x + -clip z (z x) j ≤ 0)]
          ring
        · simp [mark,hi,hj]
      rw [mass,eq,variation_mark]
      linarith only [ih',mul_le_mul_of_nonneg_left (noCut u hu) (sub_nonneg.mpr ux.le)]
    · have zero (i : V) : clip z u i = 0 :=
        max_eq_right (sub_nonpos.mpr (le_of_not_gt fun h =>
          he ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
      simp [variation,zero]

theorem young (g : V → ℝ) (r : ℝ) :
    6*r*variation G (fun i => g i^2) ≤ grad G g + 36*r^2*energy g := by
  have eq : 36*r^2*energy g =
      18*r^2*((∑ i, ∑ j, G.a i j * g i^2)+(∑ i, ∑ j, G.a i j * g j^2)) := by
    rw [marginal' G (fun i => g i^2),marginal G (fun i => g i^2)]
    unfold energy
    ring
  rw [eq]
  simp only [variation,grad,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_left_comm (6*r),← mul_add, mul_left_comm (18*r^2),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (G.pos _ _)
  rcases le_total (g i^2) (g j^2) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [sq_nonneg ((g j-g i)-3*r*(g i+g j)),sq_nonneg (3*r*(g i-g j))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [sq_nonneg ((g i-g j)-3*r*(g i+g j)),sq_nonneg (3*r*(g i-g j))]

theorem truncate (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) (mass : ∑ i, f i = 1)
    {b : ℝ} (hb : 0 < b) (large : 4*b ≤ energy f) :
    energy f ≤ 2*energy (clip f b) ∧ grad G (clip f b) ≤ grad G f ∧
    (upper f b).card * b ≤ 1 := by
  refine ⟨?_,?_,?_⟩
  · have h : energy f ≤ energy (clip f b) + 2*b*∑ i, f i := by
      unfold energy
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      rcases le_total (f i) b with h | h
      · rw [clip,max_eq_right (sub_nonpos.mpr h)]
        nlinarith [hf i]
      · rw [clip,max_eq_left (sub_nonneg.mpr h)]
        nlinarith
    rw [mass] at h
    linarith
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (G.pos i j)
    rw [clip,clip]
    rcases le_total (f i) b with hi | hi <;> rcases le_total (f j) b with hj | hj
    · rw [max_eq_right (sub_nonpos.mpr hi),max_eq_right (sub_nonpos.mpr hj)]
      nlinarith [sq_nonneg (f i-f j)]
    · rw [max_eq_right (sub_nonpos.mpr hi),max_eq_left (sub_nonneg.mpr hj)]
      nlinarith [sq_nonneg (b-f i)]
    · rw [max_eq_left (sub_nonneg.mpr hi),max_eq_right (sub_nonpos.mpr hj)]
      nlinarith [sq_nonneg (b-f j)]
    · rw [max_eq_left (sub_nonneg.mpr hi),max_eq_left (sub_nonneg.mpr hj)]
      exact le_of_eq (by ring)
  · have h : ∑ _i ∈ upper f b, b ≤ ∑ i, f i :=
      (sum_le_sum (fun i hi => (mem_filter.mp hi).2.le)).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i))
    simpa [mass,nsmul_eq_mul] using h

theorem clip_iff (x t b : ℝ) (ht : 0 ≤ t) :
    t < (max (x - b) 0)^2 ↔ b+√t < x := by
  rw [← Real.sqrt_lt (by linarith : 0 ≤ t) (le_max_right _ _), lt_max_iff]
  simp only [not_lt.mpr (Real.sqrt_nonneg t),or_false]
  constructor <;> intro h <;> linarith

theorem energy_contra {p v a d w e : ℝ} (hp : 0 < p) (ha : 0 < a)
    (he : a ≤ 2*w) (hg : d ≤ e) (low : e ≤ 20*p*a)
    (coa : 2*(7*√p)*w ≤ v)
    (hy : 6*√p*v ≤ d + 36*(√p)^2*w) : False := by
  have h := (mul_le_mul_of_nonneg_left coa (by positivity : 0 ≤ 6*√p)).trans hy
  rw [show 6*√p*(2*(7*√p)*w) = 84*(√p)^2*w by ring, Real.sq_sqrt hp.le] at h
  have hw : 0 < w := by linarith
  linarith only [h,hg,low,mul_le_mul_of_nonneg_left he hp.le,mul_pos hp hw]

theorem layer_bound (g : V → ℝ) (a : ℝ)
    (noCut : ∀ t : ℝ, 0 ≤ t → a*(upper (fun i => g i^2) t).card ≤
      boundary G (upper (fun i => g i^2) t)) :
    2*a*energy g ≤ variation G (fun i => g i^2) := by
  have coa := coarea G _ _ noCut 0 le_rfl
  have eq : clip (fun i => g i^2) 0 = fun i => g i^2 := by
    funext i
    simp [clip,sq_nonneg]
  rw [eq] at coa
  exact coa

theorem upper_sq (f : V → ℝ) (b t : ℝ) (ht : 0 ≤ t) :
    upper (fun i => (clip f b i)^2) t = upper f (b+√t) := by
  ext i
  unfold upper
  rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
  exact clip_iff (f i) t b ht

theorem sweep (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) (mass : ∑ i, f i = 1)
    {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (large : 4*b ≤ energy f)
    (low : grad G f ≤ 20*p*energy f) :
    ∃ u : ℝ, 0 ≤ u ∧ (upper f u).Nonempty ∧ (upper f u).card*b ≤ 1 ∧
      boundary G (upper f u) ≤ 7*√p*(upper f u).card := by
  obtain ⟨he,hg,hc⟩ := truncate G f hf mass hb large
  let g := clip f b
  let z := fun i => g i ^ 2
  by_contra! H
  have noCut (t : ℝ) (ht : 0 ≤ t) : 7*√p*(upper z t).card ≤ boundary G (upper z t) := by
    unfold z g
    rw [upper_sq f b t ht]
    have sub : upper f (b+√t) ⊆ upper f b := fun i hi => mem_filter.mpr
      ⟨mem_univ _,lt_of_le_of_lt (le_add_of_nonneg_right (sqrt_nonneg t)) (mem_filter.mp hi).2⟩
    rcases eq_empty_or_nonempty (upper f (b+√t)) with h | h
    · simp [h,boundary]
    · exact (H _ (by positivity) h ((mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card sub)) hb.le).trans hc)).le
  have a : 0 < energy f := lt_of_lt_of_le (mul_pos (by norm_num) hb) large
  exact energy_contra hp a he hg low (layer_bound G g (7*√p) noCut) (young G g (√p))

/-- A small positive-boundary witness implies an enumerable sweep cut.
The input chain may have loops and need not be connected. -/
theorem walk_cut (s : Finset V) (hs : s.Nonempty) {p k : ℝ}
    (h : 0 < p) (hp : p ≤ 1) (hk : 0 < k) (size : s.card ≤ k)
    (small : boundary G s ≤ p*s.card) (j : ℕ)
    (time : log k ≤ ((2^j:ℕ):ℝ)*p) (time' : ((2^j:ℕ):ℝ)*p ≤ 2*log k) :
    ∃ x ∈ s, ∃ t < 2^j, ∃ u : ℝ, 0 ≤ u ∧
      let S := upper ((lazyStep G)^[t] (point x)) u
      S.Nonempty ∧ (S.card:ℝ) ≤ 4*k^5 ∧ boundary G S ≤ 7*√p*S.card := by
  obtain ⟨x,hx,t,ht,a,d⟩ := low_gradient G s hs h.le hp hk size small j time time'
  obtain ⟨hf,hm⟩ := preserve G x t
  obtain ⟨u,hu,hn,hb,he⟩ := sweep G _ hf hm (b := 1/(4*k^5)) (by positivity) h
    (by rw [show 4*(1/(4*k^5)) = 1/k^5 by field_simp]; exact a) d
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul] at hb
  exact ⟨x,hx,t,ht,u,hu,hn,hb,he⟩

end MapEquation.Walk
