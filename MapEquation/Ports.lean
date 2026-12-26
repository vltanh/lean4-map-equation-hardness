module

public import MapEquation.Scales

/-! Replacement of vertices by ported blocks. The representative is
chosen once for the full laminar family, independently of the cut. -/
@[expose] public noncomputable section
namespace MapEquation.Ports
open Finset Real Hier Grid
open scoped Classical
variable {U T C : Type*} [DecidableEq U] [Fintype T] [Fintype C] [DecidableEq C]

theorem intersect_majorities (B A A' : Finset U)
    (h : B.card < 2*(B ∩ A).card) (h' : B.card < 2*(B ∩ A').card) :
    ∃ x ∈ B, x ∈ A ∧ x ∈ A' := by
  have hb : (B ∩ A ∪ B ∩ A').card ≤ B.card :=
    card_le_card (union_subset inter_subset_left inter_subset_left)
  have hh := card_union_add_card_inter (B ∩ A) (B ∩ A')
  have hn : 0 < (B ∩ A ∩ (B ∩ A')).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp hn
  simp only [mem_inter] at hx
  exact ⟨x,hx.1.1,hx.1.2,hx.2.2⟩

theorem representative (G : Tree U T) (B : Finset U) (hB : B.Nonempty) :
    ∃ x ∈ B, ∀ v, B.card < 2*(B ∩ G.block v).card → x ∈ G.block v := by
  let A := univ.filter fun v => B.card < 2*(B ∩ G.block v).card
  by_cases h : A.Nonempty
  · obtain ⟨v,hv,hm⟩ := exists_min_image A (fun v => (G.block v).card) h
    have ht := (mem_filter.mp hv).2
    obtain ⟨x,hx,ha,_⟩ := intersect_majorities _ _ _ ht ht
    refine ⟨x,hx,fun w hw => ?_⟩
    obtain ⟨y,_,hy,hz⟩ := intersect_majorities _ _ _ ht hw
    rcases G.nested v w y hy hz with l|l
    · exact l ha
    · have eq := eq_of_subset_of_card_le l (hm w (mem_filter.mpr ⟨mem_univ _,hw⟩))
      rwa [eq]
  · obtain ⟨x,hx⟩ := hB
    exact ⟨x,hx,fun v hv => (h ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩).elim⟩

def cell (B : Finset U) (lab : U → C) (j : C) := B.filter fun x => lab x = j

/-- Each marked vertex has one external incidence. Summing the
minority inequalities counts every internal crossing twice. -/
theorem disagree (B ports : Finset U) (lab : U → C) (x : U)
    (bd : Finset U → ℝ) (internal : ℝ)
    (major : ∀ j, B.card < 2*(cell B lab j).card → lab x = j)
    (nonneg : ∀ A, 0 ≤ bd A)
    (localBound : ∀ A ⊆ B, 2*A.card ≤ B.card →
      2 * ((ports ∩ A).card : ℝ) ≤ bd A)
    (count : ∑ j, bd (cell B lab j) = 2*internal) :
    (((ports ∩ B).filter fun y => lab x ≠ lab y).card : ℝ) ≤ internal := by
  let D := (ports ∩ B).filter fun y => lab x ≠ lab y
  have h (j : C) : 2 * ((D.filter fun y => lab y = j).card : ℝ) ≤ bd (cell B lab j) := by
    by_cases he : lab x = j
    · have e : (D.filter fun y => lab y = j) = ∅ := by
        ext y
        simp [D,he]
        aesop
      rw [e,card_empty,Nat.cast_zero,mul_zero]
      exact nonneg _
    have hs := le_of_not_gt (mt (major j) he)
    apply le_trans _ (localBound _ (filter_subset _ _) hs)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    simp only [mem_filter,mem_inter,D] at hy ⊢
    exact ⟨hy.1.1.1,hy.1.1.2,hy.2⟩
  have t := sum_le_sum (s := univ) fun j _ => h j
  have eq : ∑ j, ((D.filter fun y => lab y = j).card : ℝ) = (D.card:ℝ) := by
    simpa using sum_fiberwise D lab (fun _ => (1:ℝ))
  rw [← mul_sum, eq, count] at t
  change (D.card:ℝ) ≤ internal
  linarith

/-- Upper codebooks scale uniformly. The additional leaf books have
exit to visit ratio a. -/
theorem lift_identity {a k b L : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < b) :
    a*L + b * (f ((1+a)/b) - k*f (1/(b*k)) - f (a/b)) =
    a*L + log k + f (1+a) - f a := by
  have hp : 0 < 1+a := by positivity
  unfold f
  rw [log_div hp.ne' hb.ne',log_div one_ne_zero (mul_pos hb hk).ne',log_one,
    log_mul hb.ne' hk.ne', log_div ha.ne' hb.ne']
  field_simp
  ring

theorem project_gap {α z y H β r E B X Y : ℝ} (hr : 0 ≤ r) (hH : 0 < H)
    (no : α*z*H - E ≤ X) (yes : Y ≤ α*y*H + β*H + B)
    (margin : (E + r*B)/H < α*(z-r*y)-r*β) :
    r*Y < X := by
  rw [div_lt_iff₀ hH] at margin
  linarith only [margin,no,mul_le_mul_of_nonneg_left yes hr]

omit [DecidableEq C] in
/-- Summing over the common finite thresholds, with logarithmic increments.
The conclusion compares the two total log costs without any regularity
hypothesis on the original graph. -/
theorem projection (t : ℝ) (ht : 0 ≤ t) (width old induced external changes
    internal : C → ℝ) (hw : ∀ j, 0 ≤ width j)
    (restriction : ∀ j, old j ≤ induced j)
    (rounding : ∀ j, t * induced j ≤ external j + changes j)
    (ports : ∀ j, changes j ≤ internal j) :
    t * ∑ j, width j * old j ≤ ∑ j, width j * (external j + internal j) := by
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw j)
  exact (mul_le_mul_of_nonneg_left (restriction j) ht).trans
    ((rounding j).trans (add_le_add le_rfl (ports j)))

/-- Monotonicity when the count of one cut is raised in its book
and the parent. This also works at a zero boundary. -/
theorem count_monotone {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    f (a+x) + f (b+x) - 2*f x ≤ f (a+y) + f (b+y) - 2*f y := by
  have step (u : ℝ) (hu : 0 ≤ u) : f (u+x) - f x ≤ f (u+y) - f y := by
    by_cases h : y = 0
    · have h0 : x = 0 := by linarith
      simp [h,h0]
    have hy := lt_of_le_of_ne (hx.trans hxy) (Ne.symm h)
    have ht := tangent hy hx
    by_cases hh : u+x = 0
    · have hu' : u = 0 := by linarith
      simp [hu']
    have hux : 0 < u+x := lt_of_le_of_ne (add_nonneg hu hx) (Ne.symm hh)
    have hp := tangent hux (show 0 ≤ u+y by positivity)
    unfold price f at *
    by_cases hsmall : y ≤ u+x
    · linarith only [hp,ht,mul_le_mul_of_nonneg_right (log_le_log hy hsmall) (sub_nonneg.mpr hxy)]
    · have hz := tangent hy (add_nonneg hu hy.le)
      have ht' := tangent hux hx
      unfold price f at *
      linarith only [hz,ht',mul_le_mul_of_nonneg_right (log_le_log hux (le_of_not_ge hsmall)) hu]
  linarith [step a ha,step b hb]

end MapEquation.Ports
