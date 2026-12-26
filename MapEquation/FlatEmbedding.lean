module

public import MapEquation.HierarchicalGap

/-! A genuine depth-two witness in the class of all finite hierarchies. -/
@[expose] public noncomputable section
namespace MapEquation.Hier
open Real Finset Grid
set_option linter.unusedSectionVars false
variable {U S P : Type*} [Fintype U] [Nonempty U] [DecidableEq U]
  [Fintype P] [Nonempty P] [Fintype S] [DecidableEq S] [Nontrivial S]

def cell (c : U → S) (v : Option S) : Finset U :=
  match v with
  | none => univ
  | some s => univ.filter (fun x => c x = s)

@[simp] theorem cell_some (c : U → S) (s : S) (x : U) : x ∈ cell c (some s) ↔ c x = s := by
  simp [cell]

theorem cell_proper {c : U → S} (hc : Function.Surjective c) (s : S) :
    cell c (some s) ≠ cell c none := by
  obtain ⟨t,ht⟩ := exists_ne s
  obtain ⟨x,hx⟩ := hc t
  intro he
  have h : x ∈ cell c (some s) := he.symm ▸ (show x ∈ cell c none from mem_univ x)
  exact ht (hx.symm.trans ((cell_some _ _ _).mp h))

def flat {c : U → S} (hc : Function.Surjective c) : Tree U (Option S) where
  block := cell c
  nonempty := by
    rintro (_|s)
    · exact univ_nonempty
    · obtain ⟨x,hx⟩ := hc s
      exact ⟨x,(cell_some _ _ _).mpr hx⟩
  inj := by
    rintro (_|s) (_|t) h
    · rfl
    · exact False.elim (cell_proper hc t h.symm)
    · exact False.elim (cell_proper hc s h)
    · obtain ⟨x,hx⟩ := hc s
      have he := (cell_some c s x).mpr hx
      rw [h,cell_some] at he
      exact congrArg some (hx.symm.trans he)
  nested := by
    rintro (_|s) (_|t) x hx hy
    · exact Or.inl (Subset.rfl)
    · exact Or.inr (subset_univ _)
    · exact Or.inl (subset_univ _)
    · rw [cell_some] at hx hy
      rw [hx.symm.trans hy]
      exact Or.inl (Subset.rfl)
  join := fun x y => if c x = c y then some (c x) else none
  left := by intro x y; split <;> simp [cell]
  right := by intro x y; split <;> simp_all [cell]
  least := by
    rintro x y (_|s) hx hy
    · exact subset_univ _
    · rw [cell_some] at hx hy
      rw [hx,hy,ite_eq_left rfl]

variable (G : Regular U P) {c : U → S} (hc : Function.Surjective c)

theorem flat_split (s : S) : splitMass G (flat hc) (some s) = inside G c s := by
  unfold splitMass inside
  rw [prod_av]
  congr 1
  funext x
  congr 1
  funext i
  simp only [atBook, flat]
  by_cases h : c x = c (G.nbr x i)
  · simp [h]
  · have h' : ¬ (c x = s ∧ c (G.nbr x i) = s) := fun h1 => h (h1.1.trans h1.2.symm)
    simp [h,h']

theorem flat_flow (s : S) : exitOf G (flat hc) (some s) = visits c s * rate G c s := by
  have he : exitOf G (flat hc) (some s) + inside G c s = visits c s := by
    unfold exitOf flow inside visits
    rw [prod_av, ← av_add]
    congr 1
    funext x
    rw [← av_add]
    apply Eq.trans _ (Grid.const (X := P) _)
    congr 1
    funext i
    simp only [flat, cell_some]
    by_cases h : c x = s <;> by_cases k : c (G.nbr x i) = s <;> simp [h,k]
  rw [rate, mul_sub, mul_one, mul_div_cancel₀ _ (visits_pos hc s).ne']
  linarith

theorem flat_root :
    splitMass G (flat hc) none = ∑ s, visits c s * rate G c s := by
  have h := split_total G (flat hc)
  rw [Fintype.sum_option] at h
  simp_rw [flat_split] at h
  have hh (s : S) : visits c s * rate G c s = visits c s - inside G c s := by
    rw [rate, mul_sub, mul_one, mul_div_cancel₀ _ (visits_pos hc s).ne']
  simp_rw [hh]
  rw [sum_sub_distrib, (rates_of_graph G hc).total]
  linarith

theorem flat_cost : mapCost G (flat hc) = Grid.code G c := by
  have he : exitOf G (flat hc) none = 0 := by
    simp [exitOf, flow, flat, cell]
  unfold mapCost Grid.code Grid.length expanded
  rw [Fintype.sum_option, he, flat_root, add_assoc]
  have zero (x : ℝ) : charge 0 x = f x := by simp [charge, f]
  rw [zero]
  congr 2
  apply sum_congr rfl
  intro s _
  rw [flat_flow,flat_split,charge]
  congr 2
  have hh : visits c s * rate G c s = visits c s - inside G c s := by
    rw [rate, mul_sub, mul_one, mul_div_cancel₀ _ (visits_pos hc s).ne']
  linarith

variable {X I D E V : Type*} [Fintype X] [Nonempty X] [Nontrivial X] [DecidableEq X]
  [Fintype I] [Nonempty I] [DecidableEq I] [Fintype D] [Nonempty D]
  [Fintype V] [Fintype E] [Nonempty E]

theorem hierarchy_yes (G : Regular (X × X × I) P) (edges : E → Edge V)
    (L R : V → D → I) (π : I → V) (hl : ∀ v k, π (L v k) = v)
    (hr : ∀ v k, π (R v k) = v) {err y : ℝ} (hy : y ≤ 1)
    (p : V → ℝ) (hp : integral p) (hyes : y ≤ score2 edges p)
    (mix : saving edges (visits (honest (X := X) π p)) (boardOf (honest π p) L)
      (boardOf (honest π p) R) ≤ edgeSaving G (honest π p) + err) :
    mapCost G (flat (honest_onto π p)) ≤ coeff y * log (size (X × X × I)) +
      (log (size I) + err + 4) := by
  rw [flat_cost]
  exact graph_yes G edges L R π hl hr hy p hp hyes mix

end MapEquation.Hier
