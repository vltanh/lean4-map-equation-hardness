import MapEquation.Cubic
import MapEquation.Calibration

/-! The two alternatives of the reduction, with quantifiers over all finite
partitions. No graph cut estimates are assumed of candidate partitions. -/
noncomputable section
namespace MapEquation
open Real Finset Cycles
open scoped Classical

variable {U J R C : Type} [Fintype U] [Fintype J] [Fintype R] [Fintype C]

def Factor (G : Atoms U) : Prop :=
  ∃ (I : Type) (P : Finset I) (S : I → Finset U),
    (P : Set I).PairwiseDisjoint S ∧ (∀ i ∈ P, G.path (S i)) ∧
    ∑ i ∈ P, ((S i).card : ℝ) = size U

def HasCode (a : ℝ) (cut : ModuleSet U J → ℝ) (threshold : ℝ) : Prop :=
  ∃ (I : Type) (P : Finset I) (M : I → ModuleSet U J),
    Partition P M ∧ code a cut P M ≤ threshold

/-- The hypotheses here concern only the matching. They count outgoing
foreign endpoints and directed internal links, with both directions
included. All cycle edges stay at their own atom. -/
structure Bundles (G : Atoms U) (D : Wiring U R C) : Prop where
  endpoints : ∀ u, (∑ j : R × C, if (D.mate (u,j)).1 ≠ u then (1:ℝ) else 0) = 3000
  internal : ∀ S : Finset U,
    (∑ v : V U R C, if v.1 ∈ S ∧ (D.mate v).1 ∈ S ∧ (D.mate v).1 ≠ v.1
      then (1:ℝ) else 0) = 2000 * (G.strong S : ℝ) + 2 * G.weak S

variable {G : Atoms U} {D : Wiring U R C} {a : ℝ} {cut : ModuleSet U J → ℝ}

theorem Bundles.realizes (b : Bundles G D) : Realizes G D := by
  intro S
  let m := mark (full S : ModuleSet U (R × C))
  let w (v : V U R C) : ℝ := if v.1 ∈ S ∧ (D.mate v).1 ≠ v.1 then 1 else 0
  let z (v : V U R C) : ℝ := if v.1 ∈ S ∧ (D.mate v).1 ∈ S ∧
      (D.mate v).1 ≠ v.1 then 1 else 0
  have hw : ∑ v, w v = 3000 * (S.card:ℝ) := by
    rw [Fintype.sum_prod_type, Rows.cardinal S, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ S
    · simpa [w,hu] using b.endpoints u
    · simp [w,hu]
  have hz : ∑ v, z v = 2000 * (G.strong S:ℝ) + 2 * G.weak S := b.internal S
  have he (v : V U R C) : |m v - m (D.mate v)| = w v + w (D.mate v) - 2*z v := by
    simp only [m,mark,full,w,z,D.involution]
    by_cases h : (D.mate v).1 = v.1
    · simp [h]
    · by_cases hu : v.1 ∈ S <;> by_cases hv : (D.mate v).1 ∈ S <;>
        norm_num [hu,hv, h, Ne.symm h]
  change (∑ v, |m v - m (D.mate v)|) / 2 = _
  rw [sum_congr rfl (fun v _ => he v), sum_sub_distrib, sum_add_distrib,
    Equiv.sum_comp D.mate w, ← mul_sum, hw, hz]
  unfold Atoms.boundary
  ring

variable [Nonempty U] [Nonempty J] [Nonempty R] [Nonempty C]

/-- This definition includes the exact recognition statement as well as
soundness below every threshold strictly inside the promised gap. -/
def Reduces (G : Atoms U) (a : ℝ) (cut : ModuleSet U J → ℝ) : Prop :=
  (Factor G ↔ HasCode a cut (refCost U J a)) ∧
  (∀ (δ K : ℝ), PackingBound G δ → K < refCost U J a + 0.0001 * δ →
    ¬HasCode a cut K)

theorem reduction (t : Tune a (target a (size U))) (B : Blocks G a cut) :
    Reduces G a cut := by
  constructor
  · constructor
    · rintro ⟨I,P,S,hd,hp,hs⟩
      obtain ⟨M,p,he⟩ := lift_paths t B S hd hp hs
      exact ⟨I,P,M,p,he.le⟩
    · rintro ⟨I,P,M,p,he⟩
      have hall := (optimum_iff t B p).mp he
      let j := Classical.arbitrary J
      refine ⟨I,P,fun i => M i j,p.disjoint j,?_,p.total j⟩
      intro i hi
      obtain ⟨S,hS,hM⟩ := hall i hi
      change G.path (M i j)
      rw [hM]
      exact hS
  · rintro δ K hδ hK ⟨I,P,M,p,he⟩
    exact hK.not_ge ((soundness t B hδ p).trans he)

theorem unweighted (b : Bundles G D) (g : Geometry D)
    (big : (6400000000:ℝ) ≤ Fintype.card R)
    (t : Tune (strength R C 1) (target (strength R C 1) (size U))) :
    Reduces G (strength R C 1) (Cycles.cut D 1) :=
  reduction t (unit_blocks g b.realizes big)

theorem two_weight {E : Wiring U Unit C} (b : Bundles G E)
    {w : ℝ} (hw : 64000 ≤ w)
    (t : Tune (strength Unit C w) (target (strength Unit C w) (size U))) :
    Reduces G (strength Unit C w) (Cycles.cut E w) :=
  reduction t (weighted_blocks b.realizes hw)

theorem relative_gap {E : Wiring U Unit C} (b : Bundles G E)
    {w : ℝ} (hw : 64000 ≤ w)
    (t : Tune (strength Unit C w) (target (strength Unit C w) (size U)))
    {δ ε : ℝ} (h : PackingBound G δ) (hε : 0 ≤ ε)
    (he : ε * (log (Fintype.card (Unit × C)) + 3.2655) < 0.0001 * δ) :
    ¬HasCode (strength Unit C w) (Cycles.cut E w)
      ((1+ε) * refCost U (Unit × C) (strength Unit C w)) := by
  apply (two_weight b hw t).2 _ _ h
  linarith [mul_le_mul_of_nonneg_left (refCost_bound U (Unit × C) t) hε]

/-- A single test for a returned partition, covering simultaneous
multiplicative and additive error. Natural logarithms are used here. -/
theorem Reduces.distinguish {U J I : Type} [Fintype U] [Fintype J]
    [Nonempty U] [Nonempty J] {G : Atoms U} {a : ℝ} {cut : ModuleSet U J → ℝ}
    (D : Reduces G a cut) (t : Tune a (target a (size U)))
    {δ ε b : ℝ} (he : 0 ≤ ε)
    (margin : ε * (log (Fintype.card J) + 3.2655) + b < 0.0001 * δ)
    (promise : Factor G ∨ PackingBound G δ)
    {P : Finset I} {M : I → ModuleSet U J} (p : Partition P M)
    (approx : ∀ K, HasCode a cut K → code a cut P M ≤ (1+ε)*K+b) :
    Factor G ↔ code a cut P M ≤ (1+ε)*refCost U J a+b := by
  refine ⟨fun hf => approx _ (D.1.mp hf), fun cheap => ?_⟩
  rcases promise with hf|hn
  · exact hf
  · have h : (1+ε)*refCost U J a+b < refCost U J a + 0.0001*δ := by
      linarith only [margin, mul_le_mul_of_nonneg_left (refCost_bound U J t) he]
    exact (D.2 _ _ hn h ⟨I,P,M,p,cheap⟩).elim

end MapEquation
