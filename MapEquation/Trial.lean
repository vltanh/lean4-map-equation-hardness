module

public import MapEquation.Comparison

/-! Trial probabilities for all symbols of a mixed book. -/
@[expose] public noncomputable section
namespace MapEquation.Hier
open Real Finset Grid

private theorem support {a m z : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hz : 0 < z) :
    price z * a - z*m ≤ f a - a*log m := by
  have h := tangent (mul_pos hz hm) ha
  rw [price, log_mul hz.ne' hm.ne'] at h
  unfold price
  linarith

private theorem envelope {a m b : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    (hs : ∀ z : ℝ, 0 < z → price z * a - z*m ≤ b) : f a - a*log m ≤ b := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simp only [f,zero_mul,sub_zero]
    by_contra! hb
    have ht := hs (-b/(2*m)) (div_pos (by linarith) (by positivity))
    rw [div_mul_eq_mul_div] at ht
    have he : -b*m/(2*m) = -b/2 := by field_simp
    rw [he,mul_zero] at ht
    linarith
  · have ht := hs (a/m) (div_pos h hm)
    rw [price, log_div h.ne' hm.ne', div_mul_cancel₀ _ hm.ne'] at ht
    unfold f
    linarith

variable {U T P : Type*} [Fintype U] [Nonempty U] [DecidableEq U] [Fintype P] [Nonempty P]
  [Fintype T] [DecidableEq T]

omit [DecidableEq T] [DecidableEq U] in
theorem root_exists (B : Tree U T) : ∃ r, B.block r = univ := by
  obtain ⟨x⟩ := ‹Nonempty U›
  obtain ⟨r,_,hr⟩ := exists_max_image (univ : Finset T) (fun v => (B.block v).card)
    ⟨B.join x x,mem_univ _⟩
  obtain ⟨a,ha⟩ := B.nonempty r
  refine ⟨r, eq_univ_of_forall fun y => ?_⟩
  rcases B.nested r (B.join a y) a ha (B.left a y) with h|h
  · rw [Finset.eq_of_subset_of_card_le h (hr _ (mem_univ _))]
    exact B.right a y
  exact h (B.right a y)

/-- The trial masses of child books and direct vertex symbols partition the book. -/
theorem token_mass (B : Tree U T) {π : T → T} (hp : Parents B π) {r : T}
    (hr : B.block r = univ) (v : T) :
    tokens π (fun u => if u = r then 0 else massOf B u) v +
      tokens (leaves B) (uniform U) v = massOf B v := by
  have h (u : T) (hu : π u = v) (hn : u ≠ r) : B.block u ⊂ B.block v := by
    rw [← hu]
    exact (hp u r ⟨by rw [hr]; exact subset_univ _,fun he =>
      hn (B.inj <| Subset.antisymm (by rw [hr]; exact subset_univ _) he)⟩).1
  have hm : tokens π (fun u => if u = r then 0 else massOf B u) v =
      av (fun x => ∑ u, if π u = v ∧ u ≠ r ∧ x ∈ B.block u then (1:ℝ) else 0) := by
    rw [← sum_av]
    apply sum_congr rfl
    intro u _
    by_cases ha : π u = v <;> by_cases hb : u = r <;>
      simp [ha, hb, massOf, vol_av, Grid.const]
  have hl : tokens (leaves B) (uniform U) v =
      av (fun x => if B.join x x = v then (1:ℝ) else 0) := by
    simp only [av, div_eq_mul_inv, sum_mul, ite_mul, one_mul, zero_mul, tokens, leaves, uniform]
    rfl
  rw [hm, hl, ← av_add, massOf, vol_av]
  congr 1
  funext x
  by_cases hx : x ∈ B.block v
  · by_cases he : B.join x x = v
    · rw [sum_eq_zero]
      · simp [he,hx]
      intro u _
      split
      · rename_i hw
        have hs := B.least x x u hw.2.2 hw.2.2
        rw [he] at hs
        exact False.elim ((h u hw.1 hw.2.1).2 hs)
      rfl
    obtain ⟨u,hu,hx',hs,hm'⟩ := next_book B hp hx he
    have hn : u ≠ r := fun heq => hs.2 (by rw [heq,hr]; exact subset_univ _)
    rw [sum_eq_single u]
    · simp [hu,hn,hx',hx,he]
    · intro w _ hw
      split
      · rename_i ha
        have hs' := hm' w ha.2.2 (h w ha.1 ha.2.1)
        have ht := (hp w u ⟨hs',fun hh => hw (B.inj (Subset.antisymm hs' hh))⟩).2
        rw [ha.1] at ht
        exact False.elim (hs.2 ht)
      rfl
    simp
  · have hn : B.join x x ≠ v := fun he => hx (he ▸ B.left x x)
    rw [sum_eq_zero]
    · simp [hn,hx]
    intro w _
    split
    · rename_i ha
      exact False.elim (hx ((h w ha.1 ha.2.1).1 ha.2.2))
    rfl

/-- Summing trial codelengths cancels the discrepancy of every child symbol. -/
theorem trial_bound (G : Regular U P) (B : Tree U T) {r : T} (hr : B.block r = univ) :
    mapCost G B ≤ structural G B + log 2 *
      ∑ v, if v = r then 0 else 2 * exitOf G B v + splitMass G B v := by
  obtain ⟨π,hp⟩ := parents_exist B
  let e := exitOf G B
  let d := splitMass G B
  let m := massOf B
  let w := fun v => if v = r then 0 else m v
  let F := fun v => f (e v) - e v * log (m v)
  have he (v) : 0 ≤ e v := Grid.nonneg fun _ => by split <;> norm_num
  have hd (v) : 0 ≤ d v := Grid.nonneg fun _ => by split <;> norm_num
  have hm (v) : 0 < m v := vol_pos _ (B.nonempty v)
  have er : e r = 0 := by simp [e, exitOf, flow, hr, Grid.const]
  have localBound (v : T) :
      charge (e v) (d v) ≤ d v * log (m v) +
        log 2 * (if v = r then 0 else 2 * e v + d v) + tokens π F v - F v := by
    have hh : f (2*e v+d v) - (2*e v+d v)*log (w v+m v) ≤ F v + tokens π F v := by
      have hw : 0 ≤ w v := by unfold w; split; exact le_rfl; exact (hm v).le
      apply envelope (by linarith [he v, hd v]) (add_pos_of_nonneg_of_pos hw (hm v))
      intro z hz
      have hs (u) : price z * e u - z*w u ≤ F u := by
        by_cases hu : u = r
        · subst u; simp [w, F, er, f]
        simpa [w, hu, F] using support (he u) (hm u) hz
      have ht : price z * tokens π e v - z * tokens π w v ≤ tokens π F v := by
        unfold tokens
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        apply sum_le_sum
        intro u _
        by_cases hu : π u = v <;> simp [hu, hs u]
      have hl : price z * tokens (leaves B) (uniform U) v -
          z * tokens (leaves B) (uniform U) v ≤ 0 := by
        have hn : 0 ≤ tokens (leaves B) (uniform U) v := by
          apply sum_nonneg
          intro i _
          split
          · exact (inv_pos.mpr (size_pos U)).le
          exact le_rfl
        exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right
          (by unfold price; linarith [log_le_sub_one_of_pos hz]) hn)
      have hW : e v + (tokens π e v + tokens (leaves B) (uniform U) v) = 2*e v+d v :=
        use_eq G B hp v
      have hM : tokens π w v + tokens (leaves B) (uniform U) v = m v := token_mass B hp hr v
      rw [← hW, ← hM]
      linarith only [hs v, ht, hl]
    by_cases hv : v = r
    · subst v
      simp only [w, ite_true, zero_add, F, er, mul_zero, zero_mul, f, sub_zero, add_zero] at hh ⊢
      unfold charge f
      simp only [mul_zero, zero_add, zero_mul, sub_zero]
      linarith
    · rw [show w v + m v = 2 * m v by simp [w,hv,two_mul],
        log_mul (by norm_num) (hm v).ne'] at hh
      rw [ite_eq_right hv]
      unfold charge
      change _ ≤ _ + _ + _ - (f (e v) - e v * log (m v))
      change _ ≤ (f (e v) - e v * log (m v)) + _ at hh
      linarith only [hh]
  have H := sum_le_sum (s := univ) fun v _ => localBound v
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, token_sum, add_sub_cancel_right,
    ← mul_sum, show (∑ v, d v * log (m v)) = _ from split_law G B (fun v => log (m v))] at H
  unfold mapCost structural
  rw [add_assoc]
  exact add_le_add_right H _

theorem exit_bound (G : Regular U P) (B : Tree U T) :
    mapCost G B ≤ structural G B + log 2 + 2*log 2 * ∑ v, exitOf G B v := by
  obtain ⟨r,hr⟩ := root_exists B
  have h : (∑ v, if v = r then 0 else 2*exitOf G B v + splitMass G B v) ≤
      ∑ v, (2*exitOf G B v + splitMass G B v) := by
    apply sum_le_sum
    intro v _
    split
    · have he : 0 ≤ exitOf G B v := Grid.nonneg fun _ => by split <;> norm_num
      have hd : 0 ≤ splitMass G B v := Grid.nonneg fun _ => by split <;> norm_num
      positivity
    exact le_rfl
  rw [sum_add_distrib, split_total, ← mul_sum] at h
  linarith only [trial_bound G B hr, mul_le_mul_of_nonneg_left h
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end MapEquation.Hier
