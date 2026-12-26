module

public import MapEquation.Walk

@[expose] public noncomputable section
namespace MapEquation.Walk
open Finset Real
open scoped Classical

variable {V : Type} [Fintype V] (G : Chain V)

theorem preserve (x : V) (j : ℕ) :
    (∀ i, 0 ≤ (lazyStep G)^[j] (point x) i) ∧
    ∑ i, (lazyStep G)^[j] (point x) i = 1 := by
  induction j with
  | zero => simp [point]; intros; split <;> norm_num
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro i
      exact div_nonneg (add_nonneg (ih.1 i) (sum_nonneg (fun u _ =>
        mul_nonneg (G.pos i u) (ih.1 u)))) (by norm_num)
    · simp only [lazyStep,step,div_eq_mul_inv,← sum_mul,sum_add_distrib,marginal,ih.2]
      norm_num

theorem mass_power {p k : ℝ} (h : 0 ≤ p) (hp : p ≤ 1) (hk : 0 < k)
    (T : ℕ) (time : T*p ≤ 2*log k) :
    1/k^2 ≤ (1-p/2)^T := by
  have e : exp (-p) ≤ 1-p/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos p)]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp p)
      (show 0 ≤ 1-p/2 by linarith)]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le e T)
  rw [← exp_natCast_mul,one_div,← exp_log (show 0 < k^2 by positivity),← exp_neg,
    exp_le_exp,log_pow]
  push_cast
  linarith

theorem seed (s : Finset V) (hs : s.Nonempty) {p k : ℝ}
    (h : 0 ≤ p) (hp : p ≤ 1) (hk : 0 < k) (size : s.card ≤ k)
    (small : boundary G s ≤ p*s.card) (j : ℕ) (time : ((2^j:ℕ):ℝ)*p ≤ 2*log k) :
    ∃ x ∈ s, 1/k^5 ≤ energy ((lazyStep G)^[2^j] (point x)) := by
  have b := (mul_le_mul_of_nonneg_left (mass_power h hp hk _ time)
    (Nat.cast_nonneg s.card)).trans (dyadic G s hs hp small j)
  rw [dot_mark] at b
  have av : ∑ _x ∈ s, 1/k^2 ≤ ∑ x ∈ s, (lazyStep G)^[2^j] (mark s) x := by
    simpa [nsmul_eq_mul] using b
  obtain ⟨x,hx,he⟩ := exists_le_of_sum_le hs av
  have eq : (lazyStep G)^[2^j] (mark s) x =
      dot (mark s) ((lazyStep G)^[2^j] (point x)) := by
    rw [power_adjoint]
    simp [dot,point]
  rw [eq] at he
  refine ⟨x,hx,?_⟩
  have hc := (pow_le_pow_left₀ (by positivity) he 2).trans (cs _ _)
  rw [mark_energy] at hc
  have en (f : V → ℝ) : 0 ≤ energy f := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ hk
  rw [show k*(1/k^5) = (1/k^2)^2 by field_simp]
  exact hc.trans (mul_le_mul_of_nonneg_right size (en _))

theorem slow (E : ℕ → ℝ) (T : ℕ) (ht : 0 < T) (mono : Antitone E)
    (init : E 0 = 1) {k p : ℝ} (hk : 0 < k) (final : 1/k^5 ≤ E T)
    (time : log k ≤ T*p) :
    ∃ j < T, 1/k^5 ≤ E j ∧ E j - E (j+1) ≤ 5*p*E j := by
  have pos (j : ℕ) (hj : j ≤ T) : 0 < E j :=
    lt_of_lt_of_le (by positivity : 0 < 1/k^5) (final.trans (mono hj))
  have hlog : log (E 0) - log (E T) ≤ ∑ _j ∈ range T, 5*p := by
    have h := log_le_log (by positivity) final
    rw [log_div (by norm_num) (by positivity), log_one,log_pow] at h
    rw [init,log_one,sum_const,card_range,nsmul_eq_mul]
    push_cast at h
    linarith
  rw [← sum_range_sub' (fun j => log (E j)) T] at hlog
  obtain ⟨j,hj,he⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr ht.ne') hlog
  have hj' := mem_range.mp hj
  have h0 := pos j hj'.le
  have h1 := pos (j+1) hj'
  have hh := log_le_sub_one_of_pos (div_pos h1 h0)
  rw [log_div h1.ne' h0.ne'] at hh
  have h2 : 1-5*p ≤ E (j+1) / E j := by linarith
  exact ⟨j,hj',final.trans (mono hj'.le),by linarith [(le_div_iff₀ h0).mp h2]⟩

theorem low_gradient (s : Finset V) (hs : s.Nonempty) {p k : ℝ}
    (h : 0 ≤ p) (hp : p ≤ 1) (hk : 0 < k) (size : s.card ≤ k)
    (small : boundary G s ≤ p*s.card) (j : ℕ)
    (time : log k ≤ ((2^j:ℕ):ℝ)*p) (time' : ((2^j:ℕ):ℝ)*p ≤ 2*log k) :
    ∃ x ∈ s, ∃ t < 2^j, 1/k^5 ≤ energy ((lazyStep G)^[t] (point x)) ∧
      grad G ((lazyStep G)^[t] (point x)) ≤ 20*p*energy ((lazyStep G)^[t] (point x)) := by
  obtain ⟨x,hx,b⟩ := seed G s hs h hp hk size small j time'
  let f (i : ℕ) := (lazyStep G)^[i] (point x)
  have hd (i : ℕ) : grad G (f i) ≤ 4*(energy (f i) - energy (f (i+1))) := by
    unfold f
    rw [Function.iterate_succ_apply']
    exact decay _ _
  have hm : Antitone fun i => energy (f i) := by
    apply antitone_nat_of_succ_le
    intro i
    have hn : 0 ≤ grad G (f i) := sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (G.pos u v) (sq_nonneg _)
    linarith [hd i]
  have e0 : energy (f 0) = 1 := by simp [energy,f,point]
  obtain ⟨t,ht,hl,hu⟩ := slow _ (2^j) (by positivity) hm e0 hk b time
  exact ⟨x,hx,t,ht,hl,by change grad G (f t) ≤ 20*p*energy (f t); linarith [hd t]⟩

end MapEquation.Walk
