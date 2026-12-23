import MapEquation.Collision

/-! Soundness for unbounded-depth hierarchies on the regular graph,
using the two collision discrepancies and the edge expansion bound. -/
noncomputable section
namespace MapEquation.Hier
open Real Finset Grid
set_option linter.unusedSectionVars false

variable {X I D P T V E : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype I] [Nonempty I] [DecidableEq I] [Fintype D] [Nonempty D]
  [Fintype P] [Nonempty P] [Fintype V] [Fintype E] [Nonempty E]
  [Fintype T] [DecidableEq T]

local notation "U" => X × X × I

def discrepancy (G : Regular U P) (edges : E → Edge V) (L R : V → D → I)
    (c : U → Finset U) (δ : ℝ) :=
  collision G c ≤ idealHit edges (boardOf c L) (boardOf c R) + δ

theorem coarse_cut (G : Regular U P) (B : Tree U T) (edges : E → Edge V) (L R : V → D → I)
    {a θ δ : ℝ} (ha : 1 / size U ≤ a) (ht : 0 ≤ θ) (hb : size I * a ≤ θ^2)
    (mix : discrepancy G edges L R (cut B a) δ) :
    ∃ p, integral p ∧ collision G (cut B a) ≤ (1+score2 edges p)/4 + 2*θ + δ := by
  have h : ∀ s, size I * visits (cut B a) s ≤ θ^2 := fun s =>
    (mul_le_mul_of_nonneg_left (cut_small B ha s) (size_pos I).le).trans hb
  obtain ⟨p,hp,hs⟩ := collision_decode edges (coarse ht h) zero_le_one
    (fits_of_graph (cut B a) L) (fits_of_graph (cut B a) R)
  unfold discrepancy at mix
  exact ⟨p,hp,by linarith only [hs,mix]⟩

theorem fine_cut (G : Regular U P) (B : Tree U T) (edges : E → Edge V) (L R : V → D → I)
    {a b δ : ℝ} (ha : 1 / size U ≤ a / size X) (hb : size I * a ≤ b)
    (mix : discrepancy G edges L R (cut B (a / size X)) δ) :
    collision G (cut B (a / size X)) ≤ b + δ := by
  have h : ∀ s, size X * (size I * visits (cut B (a / size X)) s) ≤ b := by
    intro s
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (cut_small B ha s) (size_pos I).le) (size_pos X).le)
    rw [mul_left_comm, mul_div_cancel₀ _ (size_pos X).ne']
    exact hb
  obtain ⟨_,_,hs⟩ := collision_decode edges (fine h) le_rfl
    (fits_of_graph (cut B (a / size X)) L) (fits_of_graph (cut B (a / size X)) R)
  unfold discrepancy at mix
  linarith only [mix,hs]

theorem score_nonneg (edges : E → Edge V) {p : V → ℝ} (hp : integral p) :
    0 ≤ score2 edges p := by
  apply Grid.nonneg
  intro i
  unfold value sat
  rcases hp (edges i).u with hu|hu <;> rcases hp (edges i).v with hv|hv <;>
    simp [hu,hv] <;> split <;> norm_num

def error (H a θ δ : ℝ) := (θ + θ^2 + 3*δ/2)*H - log a

/-- Constructive soundness. A single integral assignment witnesses both
bounds, even when the input hierarchy has branches of different lengths. -/
theorem hierarchy_decode (G : Regular U P) (B : Tree U T) (edges : E → Edge V)
    (L R : V → D → I) {a θ δ γ : ℝ}
    (ha : 1 / size U ≤ a / size X) (hu : a ≤ 1) (ht : 0 ≤ θ)
    (hb : size I * a ≤ θ^2) (hd : 0 ≤ δ)
    (mix₁ : discrepancy G edges L R (cut B a) δ)
    (mix₂ : discrepancy G edges L R (cut B (a / size X)) δ)
    (hg : 0 < γ) (h1 : γ ≤ 1) (ex : Expands G γ) :
    ∃ p, integral p ∧
      coeff (score2 edges p) * log (size U) - error (log (size U)) a θ δ ≤ structural G B ∧
      coeff (score2 edges p) * log (size U) - error (log (size U)) a θ δ +
        log γ - 1 ≤ mapCost G B := by
  have hx : 1 ≤ size X := by unfold size; exact_mod_cast Fintype.card_pos (α := X)
  have ha' : 0 < a := pos_of_mul_pos_left
    ((lt_of_lt_of_le (one_div_pos.mpr (size_pos U)) ha) : 0 < a / size X) (by positivity)
  have hco := ha.trans (div_le_self ha'.le hx)
  obtain ⟨p,hp,hc⟩ := coarse_cut G B edges L R hco ht hb mix₁
  have hf := fine_cut G B edges L R ha hb mix₂
  have ht' := two_cuts G B ha' hu hx
  have hlog : log (size X) ≤ log (size U) / 2 := by
    rw [log_card]
    linarith [log_size I]
  have hn : 0 ≤ (1+score2 edges p)/4 + 2*θ + δ := by
    have := score_nonneg edges hp
    positivity
  have hs : coeff (score2 edges p) * log (size U) - error (log (size U)) a θ δ ≤
      structural G B := by
    unfold coeff error
    linarith only [ht', mul_le_mul_of_nonneg_left hc (log_size X),
      mul_le_mul_of_nonneg_left hf (log_size U), mul_le_mul_of_nonneg_right hlog hn]
  exact ⟨p,hp,hs,by linarith only [hs, structural_lower G B hg h1 ex]⟩

theorem hierarchy_no (G : Regular U P) (B : Tree U T) (edges : E → Edge V)
    (L R : V → D → I) {a θ δ γ n : ℝ}
    (ha : 1 / size U ≤ a / size X) (hu : a ≤ 1) (ht : 0 ≤ θ)
    (hb : size I * a ≤ θ^2) (hd : 0 ≤ δ)
    (mix₁ : discrepancy G edges L R (cut B a) δ)
    (mix₂ : discrepancy G edges L R (cut B (a / size X)) δ)
    (hg : 0 < γ) (h1 : γ ≤ 1) (ex : Expands G γ)
    (hno : ∀ p, integral p → score2 edges p ≤ n) :
    coeff n * log (size U) - error (log (size U)) a θ δ + log γ - 1 ≤ mapCost G B := by
  obtain ⟨p,hp,_,hm⟩ := hierarchy_decode G B edges L R ha hu ht hb hd mix₁ mix₂ hg h1 ex
  unfold coeff at hm ⊢
  linarith only [hm, mul_le_mul_of_nonneg_right (hno p hp) (log_size U)]

end MapEquation.Hier
