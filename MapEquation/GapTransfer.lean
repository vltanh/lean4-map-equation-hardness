module

public import MapEquation.Comparison
public import MapEquation.Ports

/-! Finite hardness transfer. The same unweighted collision estimate is used
for the balanced YES partition and both cuts of any NO hierarchy. The
expander construction and hardness of the binary promise are external. -/
@[expose] public noncomputable section
namespace MapEquation.Hier
open Real Finset Grid

variable {X I D V E P T : Type} [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype I] [Nonempty I] [DecidableEq I] [Fintype D] [Nonempty D]
  [Fintype V] [Fintype E] [Nonempty E] [Fintype P] [Nonempty P]
  [Fintype T] [DecidableEq T]

local notation "U" => X × X × I

omit [Nonempty D] [Fintype V] in
/-- In the ideal experiment a balanced label always saves log Q nats
on a hit. This turns a probability discrepancy into a cost discrepancy. -/
theorem ideal_uniform (edges : E → Edge V) (L R : V → Board X D X) :
    saving edges (uniform X) L R = log (size X) * idealHit edges L R := by
  have ht (g h : Board X D X) (i j : Bool) :
      test (uniform X) g h i j = log (size X) * test (unitWeight X) g h i j := by
    simp only [test, uniform, unitWeight, log_inv, neg_neg, log_exp, one_mul,
      ← mul_sum, scale]
  unfold idealHit saving
  rw [← scale]
  congr 1
  funext e
  simp only [benefit, paired, ht]
  ring

omit [DecidableEq I] [Fintype V] in
theorem graph_uniform (G : Regular U P) (π : I → V) (p : V → ℝ) :
    edgeSaving G (honest π p) = log (size X) * collision G (honest π p) := by
  unfold edgeSaving collision
  rw [balanced, prod_av (A := U) (B := P)]
  simp only [uniform, log_inv, neg_neg, ← scale, mul_ite, mul_one, mul_zero]

variable {G : Regular (X × X × I) P} {edges : E → Edge V} {L R : V → D → I} {π : I → V}
  {ε : ℝ} (M : GridInstance G edges L R π ε)
include M

omit [Nonempty X] [Nonempty I] [Nonempty D] [Fintype V] [Nonempty E] [Nonempty P] in
theorem GridInstance.cut_discrepancy (c : U → Finset U) :
    discrepancy G edges L R c M.δ := by
  exact sub_le_iff_le_add'.mp (abs_le.mp (M.mixing _ c)).2

/-- A source score lower bound gives a balanced partition for any binary gap. -/
theorem GridInstance.encode {p : V → ℝ} (hp : integral p) {y : ℝ}
    (hy : y ≤ 1) (hs : y ≤ score2 edges p) :
    Grid.code G (honest π p) ≤ (coeff y + ε/2)*log (size U) := by
  have hm := (abs_le.mp (M.mixing _ (honest π p))).1
  have hmix : saving edges (visits (honest (X := X) π p)) (boardOf (honest π p) L)
      (boardOf (honest π p) R) ≤ edgeSaving G (honest π p) + log (size X) * M.δ := by
    rw [balanced, ideal_uniform, graph_uniform, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (log_size X)
  have bound := graph_yes G edges L R π M.left M.right hy p hp hs hmix
  linarith only [bound, M.yesError]

/-- A single assignment controls both costs of a given tree, with explicit loss. -/
theorem GridInstance.decode (B : Tree U T) {σ : T → T} (hσ : Parents B σ) :
    ∃ p, integral p ∧
      (coeff (score2 edges p) - ε/2)*log (size U) ≤ structural G B ∧
      (coeff (score2 edges p) - ε/2)*log (size U) ≤ codebooks G B σ := by
  obtain ⟨p,hp,hs,hc⟩ := hierarchy_decode G B edges L R M.fineSize M.upper M.positive
    M.coarseSize M.slack (M.cut_discrepancy _) (M.cut_discrepancy _) M.gap M.unit M.expands
  rw [codebooks_eq G B hσ]
  refine ⟨p,hp,?_,?_⟩ <;>
    linarith only [hs, hc, M.noError, log_nonpos M.gap.le M.unit]

/-- The source thresholds and approximation ratio enter only through the strict margin. -/
theorem GridInstance.binary_test {y z r : ℝ} (hy : y ≤ 1) (hr : 0 ≤ r)
    (margin : r * (coeff y + ε/2) < coeff z - ε/2) (hU : 1 < size U)
    (promise : (∃ p, integral p ∧ y ≤ score2 edges p) ∨
      (∀ p, integral p → score2 edges p ≤ z))
    (B : Tree U T) {σ : T → T} (hσ : Parents B σ)
    (approx : ∀ p, integral p → codebooks G B σ ≤ r * Grid.code G (honest π p)) :
    (∃ p, integral p ∧ y ≤ score2 edges p) ↔
      codebooks G B σ ≤ r * ((coeff y + ε/2)*log (size U)) := by
  constructor
  · rintro ⟨p,hp,hs⟩
    exact (approx p hp).trans (mul_le_mul_of_nonneg_left (M.encode hp hy hs) hr)
  · intro cheap
    rcases promise with h|hn
    · exact h
    obtain ⟨p,hp,_,hc⟩ := M.decode B hσ
    have h := mul_lt_mul_of_pos_right margin (log_pos hU)
    have hle := mul_le_mul_of_nonneg_right (hn p hp) (log_size U)
    unfold coeff at hc cheap h
    exfalso
    linarith only [hc,cheap,h,hle]

variable [Nontrivial X]

/-- Completeness including the actual parent and symbol entropy sum. -/
theorem GridInstance.witness {p : V → ℝ} (hp : integral p)
    (hy : 3/4 - 4*ε ≤ score2 edges p) :
    ∃ σ, Parents (flat (honest_onto (X := X) π p)) σ ∧
      codebooks G (flat (honest_onto π p)) σ ≤ (100/128+ε)*log (size U) := by
  have hε : 0 ≤ ε := by
    by_contra! neg
    have hu := mul_nonpos_of_nonpos_of_nonneg (show ε / 2 ≤ 0 by linarith) (log_size U)
    linarith only [M.yesError, hu, log_size I, mul_nonneg (log_size X) M.slack]
  obtain ⟨σ,hσ⟩ := parents_exist (flat (honest_onto (X := X) π p))
  refine ⟨σ,hσ,?_⟩
  rw [codebooks_eq G _ hσ, flat_cost]
  have bound := M.encode hp (by linarith : 3/4-4*ε ≤ 1) hy
  unfold coeff at bound
  linarith only [bound]

omit [Nontrivial X] in
/-- Soundness simultaneously for structural cost (for projection to
lower degree) and the full code, for every supplied laminar tree. -/
theorem GridInstance.soundness (hn : ∀ p, integral p → score2 edges p ≤ 11/16 + 4*ε)
    (B : Tree U T) {σ : T → T} (hσ : Parents B σ) :
    (101/128-ε)*log (size U) ≤ structural G B ∧
    (101/128-ε)*log (size U) ≤ codebooks G B σ := by
  obtain ⟨p,hp,hs,hc⟩ := M.decode B hσ
  have h := mul_le_mul_of_nonneg_right (hn p hp) (log_size U)
  unfold coeff at hs hc
  constructor <;> linarith only [hs,hc,h]

omit M

/-- Positive slack for every strict factor below 101/100. -/
def tolerance (r : ℝ) := (101 - 100*r) / (256*(1+r))

theorem strict_gap {r : ℝ} (hr : 1 ≤ r) (hu : r < 101/100) :
    0 < tolerance r ∧ r * (100/128 + tolerance r) < 101/128 - tolerance r := by
  have hp : 0 < 256*(1+r) := by linarith
  have he : tolerance r * (256*(1+r)) = 101 - 100*r := div_mul_cancel₀ _ hp.ne'
  exact ⟨div_pos (by linarith) hp, by linarith⟩

include M

/-- An arbitrary output tree need only compete with the balanced two-level
witnesses. Comparing its full entropy with a single threshold then decides
the binary promise. No bound is imposed on output depth or arity. -/
theorem GridInstance.distinguish {r : ℝ} (hr : 1 ≤ r) (hu : r < 101/100)
    (slack : ε ≤ tolerance r)
    (promise : (∃ p, integral p ∧ 3/4 - 4*ε ≤ score2 edges p) ∨
      (∀ p, integral p → score2 edges p ≤ 11/16 + 4*ε))
    (B : Tree U T) {σ : T → T} (hσ : Parents B σ)
    (approx : ∀ p, integral p → ∀ τ, Parents (flat (honest_onto (X := X) π p)) τ →
      codebooks G B σ ≤ r * codebooks G (flat (honest_onto π p)) τ) :
    (∃ p, integral p ∧ 3/4 - 4*ε ≤ score2 edges p) ↔
    codebooks G B σ ≤ r * ((100/128+ε) * log (size U)) := by
  have hr' : 0 ≤ r := by linarith
  constructor
  · rintro ⟨p,hp,hy⟩
    obtain ⟨τ,hτ,hcost⟩ := M.witness hp hy
    exact (approx p hp τ hτ).trans (mul_le_mul_of_nonneg_left hcost hr')
  · intro small
    rcases promise with yes | no
    · exact yes
    have hH : 0 < log (size U) := by
      rw [log_card]
      have hX : 0 < log (size X) := log_pos (by
        unfold size
        exact_mod_cast Fintype.one_lt_card (α := X))
      linarith [log_size I]
    have sep : r * (100/128+ε) < 101/128-ε := by
      linarith only [(strict_gap hr hu).2, slack, mul_le_mul_of_nonneg_left slack hr']
    rw [← mul_assoc] at small
    exact False.elim ((mul_lt_mul_of_pos_right sep hH).not_ge
      ((M.soundness no B hσ).2.trans small))

/-- After degree reduction, the algorithm need only compete with the
three-level lift. The projection is needed for just the returned tree.
The overhead is measured in nats, with no asymptotic notation. -/
theorem GridInstance.distinguish_lift {W J Q : Type} [Fintype W] [Nonempty W]
    [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype Q] [Nonempty Q]
    (F : Regular W Q) (B : Tree W J) {σ : J → J} (hσ : Parents B σ)
    (projected : Tree U T) {α k Γ r : ℝ} (hα : 0 < α) (hk : 0 < k)
    (hg : 0 < Γ) (hg' : Γ ≤ 1) (hx : Expands F Γ)
    (projection : α * structural G projected ≤ structural F B)
    (hr : 1 ≤ r) (slack : ε ≤ tolerance r)
    (overhead : r*(log k + f (1+α) - f α) + 1 - log Γ <
      α * ((101-100*r)/256) * log (size U))
    (promise : (∃ p, integral p ∧ 3/4 - 4*ε ≤ score2 edges p) ∨
      (∀ p, integral p → score2 edges p ≤ 11/16 + 4*ε))
    (approx : ∀ p, integral p → ∀ τ, Parents (flat (honest_onto (X := X) π p)) τ →
      codebooks F B σ ≤ r * (α * codebooks G (flat (honest_onto π p)) τ +
        size U * (f ((1+α)/size U) - k*f (1/(size U*k)) - f (α/size U)))) :
    (∃ p, integral p ∧ 3/4 - 4*ε ≤ score2 edges p) ↔
    codebooks F B σ ≤ r * (α * ((100/128+ε)*log (size U)) + log k + f (1+α) - f α) := by
  have hr' : 0 ≤ r := by linarith
  constructor
  · rintro ⟨p,hp,hy⟩
    obtain ⟨τ,hτ,hcost⟩ := M.witness hp hy
    have h := approx p hp τ hτ
    rw [Ports.lift_identity hα hk (size_pos U)] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hr'
    linarith only [mul_le_mul_of_nonneg_left hcost hα.le]
  · intro small
    rcases promise with yes | no
    · exact yes
    obtain ⟨τ,hτ⟩ := parents_exist projected
    have ht := (mul_le_mul_of_nonneg_left (M.soundness no projected hτ).1 hα.le).trans projection
    have he : (101-100*r)/256 ≤ (101/128-ε)-r*(100/128+ε) := by
      unfold tolerance at slack
      rw [le_div_iff₀ (by linarith : 0 < 256*(1+r))] at slack
      linarith only [slack]
    have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hα.le) (log_size U)
    rw [codebooks_eq F B hσ] at small
    exfalso
    linarith only [overhead, le, ht, structural_lower F B hg hg' hx, small]

end MapEquation.Hier
