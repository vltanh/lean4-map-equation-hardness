import MapEquation.Relative
import Mathlib.Data.Fintype.Prod

/-! Simple regular graphs with distinct neighbours indexed by a common
port type. A grid vertex has two symbols and a macro index (including
side, incidence and clone). Only a saving discrepancy is needed from
the expander construction. -/
noncomputable section
namespace MapEquation.Grid
open Real Finset
set_option linter.unusedSectionVars false
variable {U P S I X V E D : Type*}

structure Regular (U P : Type*) where
  nbr : U → P → U
  distinct : ∀ x, Function.Injective (nbr x)
  loopless : ∀ x i, nbr x i ≠ x
  symm : ∀ x i, ∃ j, nbr (nbr x i) j = x

variable [Fintype U] [Nonempty U] [Fintype P] [Nonempty P]
  [Fintype S] [DecidableEq S]
def visits (c : U → S) (s : S) := av fun x => if c x = s then (1:ℝ) else 0

def inside (G : Regular U P) (c : U → S) (s : S) :=
  av fun x => av fun i => if c x = s ∧ c (G.nbr x i) = s then (1:ℝ) else 0

def rate (G : Regular U P) (c : U → S) (s : S) := 1 - inside G c s / visits c s

def code (G : Regular U P) (c : U → S) :=
  length (log (size U)) (visits c) (rate G c)

def edgeSaving (G : Regular U P) (c : U → S) :=
  av fun x => av fun i => if c x = c (G.nbr x i) then -log (visits c (c x)) else 0

theorem visits_pos {c : U → S} (hc : Function.Surjective c) (s : S) : 0 < visits c s := by
  obtain ⟨x,hx⟩ := hc s
  apply div_pos _ (size_pos U)
  apply sum_pos'
  · intro i _; split <;> norm_num
  · exact ⟨x,mem_univ x,by simp [hx]⟩

theorem rates_of_graph (G : Regular U P) {c : U → S} (hc : Function.Surjective c) :
    Rates (visits c) (rate G c) := by
  refine ⟨visits_pos hc, ?_, ?_⟩
  · unfold visits
    rw [sum_av]
    simp
  intro s
  have h : 0 ≤ inside G c s := by
    apply nonneg; intro x; apply nonneg; intro i; split <;> norm_num
  have hu : inside G c s ≤ visits c s := by
    apply mono; intro x
    apply le_trans _ (const (X := P) _).le
    apply mono; intro i
    split_ifs with h1 h2 <;> norm_num
    exact False.elim (h2 h1.1)
  unfold rate
  exact ⟨sub_nonneg.mpr ((div_le_one (visits_pos hc s)).mpr hu),
    sub_le_self _ (div_nonneg h (visits_pos hc s).le)⟩

theorem edge_eq (G : Regular U P) {c : U → S} (hc : Function.Surjective c) :
    retained (visits c) (rate G c) = edgeSaving G c := by
  have he (s : S) : visits c s * (1 - rate G c s) * -log (visits c s) =
      av (fun x => av fun i => -log (visits c s) *
        (if c x = s ∧ c (G.nbr x i) = s then (1:ℝ) else 0)) := by
    simp only [rate, sub_sub_cancel, mul_div_cancel₀ _ (visits_pos hc s).ne', scale]
    exact mul_comm _ _
  unfold retained edgeSaving
  simp_rw [he]
  rw [sum_av]
  congr 1
  funext x
  rw [sum_av]
  congr 1
  funext i
  rw [sum_eq_single (c x)]
  · simp [eq_comm]
  · intro s _ hn
    simp [Ne.symm hn]
  · simp

variable [Fintype X] [Nonempty X] [Fintype I] [Nonempty I] [Fintype D] [Nonempty D]

theorem prod_av {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℝ) :
    av g = av (fun i => av (fun j => g (i,j))) := by
  unfold av size
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_rev, mul_assoc]

def boardOf (c : X × X × I → S) (d : V → D → I) (v : V) : Board X D S :=
  fun i j k => c (i,j,d v k)

theorem fits_of_graph (c : X × X × I → S) (d : V → D → I) (v : V) :
    Fits (size I) (visits c) (boardOf c d v) := by
  intro s
  unfold visits
  rw [prod_av]
  simp_rw [prod_av (A := X) (B := I)]
  rw [← scale]
  apply mono; intro i
  rw [← scale]
  apply mono; intro j
  apply le_trans _ (const (X := D) _).le
  apply mono; intro k
  exact one_term (fun a => if c (i,j,a) = s then (1:ℝ) else 0)
    (fun a => by dsimp only; split <;> norm_num) (d v k)

theorem log_card (X I : Type*) [Fintype X] [Nonempty X] [Fintype I] [Nonempty I] :
    log (size (X × X × I)) = 2*log (size X) + log (size I) := by
  have he : size (X × X × I) = size X * (size X * size I) := by
    simp only [size, Fintype.card_prod, Nat.cast_mul]
  rw [he, log_mul (size_pos X).ne' (mul_pos (size_pos X) (size_pos I)).ne',
    log_mul (size_pos X).ne' (size_pos I).ne']
  ring

def honest (π : I → V) (p : V → ℝ) (x : X × X × I) :=
  if p (π x.2.2) = 1 then x.1 else x.2.1

theorem honest_onto (π : I → V) (p : V → ℝ) :
    Function.Surjective (honest (X := X) π p) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact fun s => ⟨(s,s,i),by simp [honest]⟩

variable [DecidableEq X]
theorem balanced (π : I → V) (p : V → ℝ) :
    visits (honest (X := X) π p) = uniform X := by
  funext s
  unfold visits
  rw [prod_av]
  simp_rw [prod_av (A := X) (B := I)]
  let f : X → X → I → ℝ := fun i j k => if honest π p (i,j,k) = s then 1 else 0
  change av (fun i => av fun j => av (f i j)) = _
  simp_rw [swap (Y := I) (g := f _)]
  rw [swap]
  apply Eq.trans _ (const (X := I) (uniform X s))
  congr 1
  funext k
  have one : av (fun i : X => if i = s then (1:ℝ) else 0) = uniform X s := by
    simp [av, uniform]
  by_cases h : p (π k) = 1 <;> simp only [f, honest, h, if_true, if_false, const, one]

variable [Fintype V] [Fintype E] [Nonempty E]

/-- A gap for actual regular unweighted adjacency lists under a single
edge discrepancy hypothesis, measured against the two sampled boards. -/
theorem graph_no (G : Regular (X × X × I) P) (edges : E → Edge V)
    (L R : V → D → I) {c : X × X × I → S} (hc : Function.Surjective c)
    {err n : ℝ} (hn : 0 ≤ n) (hno : ∀ p, integral p → score2 edges p ≤ n)
    (mix : edgeSaving G c ≤
      saving edges (visits c) (boardOf c L) (boardOf c R) + err) :
    coeff n * log (size (X × X × I)) - (log (size I) + err + 6) ≤ code G c := by
  rw [← edge_eq G hc] at mix
  have hM : 1 ≤ size I := by unfold size; exact_mod_cast Fintype.card_pos (α := I)
  exact no_bound edges hM (log_card X I) (rates_of_graph G hc) (fits_of_graph c L)
    (fits_of_graph c R) mix hno hn

theorem graph_yes (G : Regular (X × X × I) P) (edges : E → Edge V)
    (L R : V → D → I) (π : I → V) (hl : ∀ v k, π (L v k) = v)
    (hr : ∀ v k, π (R v k) = v) {err y : ℝ} (hy : y ≤ 1)
    (p : V → ℝ) (hp : integral p) (hyes : y ≤ score2 edges p)
    (mix : saving edges (visits (honest (X := X) π p)) (boardOf (honest π p) L)
      (boardOf (honest π p) R) ≤ edgeSaving G (honest π p) + err) :
    code G (honest π p) ≤ coeff y * log (size (X × X × I)) +
      (log (size I) + err + 4) := by
  have hM : 1 ≤ size I := by unfold size; exact_mod_cast Fintype.card_pos (α := I)
  have eb (d : V → D → I) (hd : ∀ v k, π (d v k) = v) :
      boardOf (honest (X := X) π p) d = (fun v => readAxis D (p v)) := by
    funext v i j k
    simp [boardOf, honest, hd, readAxis]
  have hh := rates_of_graph G (honest_onto π p)
  rw [← edge_eq G (honest_onto π p), eb L hl, eb R hr, balanced] at mix
  rw [balanced] at hh
  unfold code
  rw [balanced]
  exact yes_bound edges hM (log_card X I) hh p hp mix hyes hy

end MapEquation.Grid
