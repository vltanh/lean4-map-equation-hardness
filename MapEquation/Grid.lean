import MapEquation.Objective

/-! Entropy-weighted agreement on a pair of lines in two labelled grids.
The extra index D allows arbitrary splits of each cell. -/
noncomputable section
namespace MapEquation.Grid
open Real Finset
set_option linter.unusedSectionVars false
variable {X Y D S : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype D] [Nonempty D]

def size (X : Type*) [Fintype X] : ℝ := Fintype.card X

theorem size_pos (X : Type*) [Fintype X] [Nonempty X] : 0 < size X := by
  unfold size
  exact_mod_cast Fintype.card_pos

theorem log_size (X : Type*) [Fintype X] [Nonempty X] : 0 ≤ log (size X) :=
  log_nonneg (by unfold size; exact_mod_cast Fintype.card_pos (α := X))

def av (g : X → ℝ) : ℝ := (∑ i, g i) / size X

theorem mono {g k : X → ℝ} (h : ∀ i, g i ≤ k i) : av g ≤ av k :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (size_pos X).le

@[simp] theorem const (a : ℝ) : av (fun _ : X => a) = a := by
  have := (size_pos X).ne'
  simp [av, size] at this ⊢

theorem av_add (g k : X → ℝ) : av (fun i => g i + k i) = av g + av k := by
  simp [av, sum_add_distrib, add_div]

theorem av_sub (g k : X → ℝ) : av (fun i => g i - k i) = av g - av k := by
  simp [av, sum_sub_distrib, sub_div]

theorem scale (a : ℝ) (g : X → ℝ) : av (fun i => a * g i) = a * av g := by
  simp [av, ← mul_sum, mul_div_assoc]

theorem swap (g : X → Y → ℝ) :
    av (fun i => av (g i)) = av (fun j => av fun i => g i j) := by
  unfold av
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_right_comm]

theorem sum_av [Fintype S] (g : S → X → ℝ) :
    (∑ s, av (g s)) = av fun x => ∑ s, g s x := by
  unfold av
  simp only [div_eq_mul_inv, ← sum_mul]; rw [sum_comm]

theorem nonneg {g : X → ℝ} (h : ∀ i, 0 ≤ g i) : 0 ≤ av g :=
  (const (X := X) 0).symm.le.trans (mono h)

theorem one_term (g : X → ℝ) (h : ∀ i, 0 ≤ g i) (i : X) :
    g i ≤ size X * av g := by
  unfold av
  rw [mul_div_cancel₀ _ (size_pos X).ne']
  exact single_le_sum (fun j _ => h j) (mem_univ i)

def line (g : X → X → D → ℝ) (i : X) := av fun j => av (g i j)
def flip (g : X → X → D → S) (j i : X) := g i j

theorem interchange (g : X → X → D → ℝ) : av (line g) = av (line (flip g)) :=
  swap (fun i j => av (g i j))

/-- If a cell of colour s is assigned to the perpendicular axis, its
perpendicular s-frequency dominates the entire s-frequency on this line. -/
theorem wrong_sq (g w : X → X → D → ℝ) (i : X)
    (hn : ∀ j k, 0 ≤ w i j k) (hu : ∀ j k, w i j k ≤ 1)
    (hp : ∀ j, 0 ≤ line (flip g) j)
    (hle : line w i ≤ line g i)
    (h : ∀ j k, 0 < w i j k → line g i ≤ line (flip g) j) :
    (line w i)^2 ≤ av (line g) := by
  rw [interchange, sq]
  conv_lhs => rhs; unfold line
  rw [← scale]
  apply mono
  intro j
  rw [← scale]
  apply le_trans _ (const (X := D) (line (flip g) j)).le
  apply mono
  intro k
  rcases (hn j k).eq_or_lt with he|he
  · rw [← he, mul_zero]; exact hp j
  exact (mul_le_mul_of_nonneg_right (hle.trans (h j k he)) he.le).trans
    (mul_le_of_le_one_right (hp j) (hu j k))

theorem log_charge {t x : ℝ} (_ht : 0 < t) (hx : 0 ≤ x) (hu : x ≤ t) :
    -log t * x ≤ 1 := by
  rcases hx.eq_or_lt with he|he
  · simp [← he]
  have hb := log_support he (show (0:ℝ) < 1 by norm_num)
  rw [log_one] at hb
  nlinarith [Real.log_le_log he hu]

theorem log_square {t x : ℝ} (_ht : 0 < t) (hx : 0 ≤ x) (hu : x^2 ≤ t) :
    -log t * x ≤ 2 := by
  rcases hx.eq_or_lt with he|he
  · simp [← he]
  have hb := Real.log_le_log (pow_pos he 2) hu
  rw [log_pow] at hb
  norm_num at hb
  nlinarith [log_charge he he.le le_rfl]

/-- Agreement of the two endpoints on a single module. -/
theorem charge_pair {μ M q A B a b : ℝ}
    (hm : 0 < μ) (hM : 1 ≤ M) (hq : 0 < q)
    (ha : 0 ≤ a) (ha' : a ≤ A) (hA : A ≤ q * (M * μ)) (hW : (A-a)^2 ≤ M * μ)
    (hb : 0 ≤ b) (hb' : b ≤ B) (hV : (B-b)^2 ≤ M * μ)
    (hU : A ≤ 1) :
    -log μ * (A*B) ≤ log q * (a*b) + (log M+3)*B + 2*A := by
  have hm' := lt_of_lt_of_le zero_lt_one hM
  have ht := mul_pos hm' hm
  have good := log_charge (mul_pos hq ht) ha (ha'.trans hA)
  rw [log_mul hq.ne' ht.ne', log_mul hm'.ne' hm.ne'] at good
  have left := log_square ht (sub_nonneg.mpr ha') hW
  have right := log_square ht (sub_nonneg.mpr hb') hV
  rw [log_mul hm'.ne' hm.ne'] at left right
  have bulk := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (Real.log_nonneg hM) hU) (hb.trans hb')
  linarith only [bulk, ha', hb', mul_le_mul_of_nonneg_right good hb,
    mul_le_mul_of_nonneg_right left (hb.trans hb'), mul_le_mul_of_nonneg_left right ha]


variable [Fintype S]
/-- One line's frequencies and fractions credited to the active axis. -/
structure Valid (M q : ℝ) (μ A a : S → ℝ) (r : ℝ) : Prop where
  total : ∑ s, A s = 1
  owned : ∑ s, a s = r
  pos : ∀ s, 0 ≤ a s
  le : ∀ s, a s ≤ A s
  small : ∀ s, A s ≤ q * (M * μ s)
  wrong : ∀ s, (A s - a s)^2 ≤ M * μ s

theorem agreement {M q r t : ℝ} {μ A B a b : S → ℝ}
    (hm : ∀ s, 0 < μ s) (hM : 1 ≤ M) (hq : 1 ≤ q)
    (u : Valid M q μ A a r) (v : Valid M q μ B b t) :
    ∑ s, -log (μ s) * (A s * B s) ≤ log q * (r*t) + (log M + 5) := by
  have up (s : S) : A s ≤ 1 := u.total ▸
    single_le_sum (fun j _ => (u.pos j).trans (u.le j)) (mem_univ s)
  have sum := sum_le_sum (s := univ) fun s _ => charge_pair (hm s) hM
    (zero_lt_one.trans_le hq) (u.pos s) (u.le s) (u.small s) (u.wrong s)
    (v.pos s) (v.le s) (v.wrong s) (up s)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    u.total, v.total] at sum
  have dot : ∑ s, a s * b s ≤ r*t := by
    rw [← u.owned, ← v.owned, sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (single_le_sum (fun j _ => v.pos j) hi) (u.pos i)
  linarith [mul_le_mul_of_nonneg_left dot (log_nonneg hq)]

variable [DecidableEq S]

def mass (g : X → X → D → S) (s : S) (i j : X) (k : D) : ℝ :=
  if g i j k = s then 1 else 0

def freq (g : X → X → D → S) (i : X) (s : S) := line (mass g s) i

def credit (g : X → X → D → S) (T : X → X → D → ℝ) (i : X) (s : S) :=
  line (fun x y k => mass g s x y k * T x y k) i

theorem line_mono {f g : X → X → D → ℝ} (h : ∀ i j k, f i j k ≤ g i j k) (i : X) :
    line f i ≤ line g i := mono fun j => mono fun k => h i j k

theorem line_nn {g : X → X → D → ℝ} (h : ∀ i j k, 0 ≤ g i j k) (i : X) :
    0 ≤ line g i := nonneg fun j => nonneg fun k => h i j k

theorem valid_line (g : X → X → D → S) (T : X → X → D → ℝ) {μ : S → ℝ} {M : ℝ}
    (hT : ∀ i j k, 0 ≤ T i j k ∧ T i j k ≤ 1)
    (hP : ∀ s, av (line (mass g s)) ≤ M * μ s)
    (sel : ∀ i j k, T i j k < 1 → freq g i (g i j k) ≤ freq (flip g) j (g i j k))
    (i : X) : Valid M (size X) μ (freq g i) (credit g T i) (line T i) := by
  have h0 (s : S) (x y : X) (k : D) : 0 ≤ mass g s x y k := by
    unfold mass; split <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold freq line
    simp_rw [sum_av (fun s j => av (mass g s i j))]
    simp only [sum_av (fun s k => mass g s i _ k), mass, sum_ite_eq, mem_univ,
      if_true, const]
  · unfold credit line
    rw [sum_av]
    simp_rw [sum_av (fun s k => mass g s i _ k * T i _ k)]
    simp [mass]
  · exact fun s => line_nn (fun x y k => mul_nonneg (h0 s x y k) (hT x y k).1) i
  · exact fun s => line_mono (fun x y k => mul_le_of_le_one_right (h0 s x y k)
      (hT x y k).2) i
  · exact fun s => (one_term _ (line_nn (h0 s)) i).trans
      (mul_le_mul_of_nonneg_left (hP s) (size_pos X).le)
  intro s
  let w := fun x y k => mass g s x y k - mass g s x y k * T x y k
  have hwe : freq g i s - credit g T i s = line w i := by
    simp only [freq, credit, line, w, av_sub]
  rw [hwe]
  apply le_trans _ (hP s)
  apply wrong_sq
  · exact fun j k => sub_nonneg.mpr (mul_le_of_le_one_right (h0 s i j k) (hT i j k).2)
  · intro j k
    have hu : mass g s i j k ≤ 1 := by unfold mass; split <;> norm_num
    exact (sub_le_self _ (mul_nonneg (h0 s i j k) (hT i j k).1)).trans hu
  · exact line_nn (fun j x k => h0 s x j k)
  · exact line_mono (fun x y k => sub_le_self _
      (mul_nonneg (h0 s x y k) (hT x y k).1)) i
  · intro j k hw
    by_cases e : g i j k = s
    · subst s
      simp [w, mass] at hw
      exact sel i j k hw
    · simp [w, mass, e] at hw

end MapEquation.Grid
