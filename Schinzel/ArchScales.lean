module

public import Schinzel.ArchJensen

@[expose] public section

/-!
# The logarithmic scales of the archimedean estimate

The parameter E bounds the logarithmic size of the derivative, the
logarithm of the inverse radius, and the logarithm of the inverse
size of one low Taylor coefficient. The same argument works at
every logarithmic scale L above a fixed multiple of E.
-/

namespace Schinzel.Arch
open Metric Real

variable {f : ℂ → ℂ} {E L R : ℝ} {j t : ℕ}

theorem derivative_witness (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hj : (j.factorial:ℝ)*exp (-E) ≤ ‖iteratedDeriv j f 0‖)
    {r : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    ∃ w : ℂ, ‖w‖ ≤ r ∧ f w ≠ 0 ∧ -E + j*log r ≤ log ‖f w‖ := by
  obtain ⟨w,hw,hd⟩ := cauchy_witness hr hR hf j
  have hj' : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hh : exp (-E)*r^j ≤ ‖f w‖ := by
    apply le_of_mul_le_mul_left _ hj'
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hj (by positivity)).trans hd
  have hp : 0 < exp (-E)*r^j := by positivity
  have hl := log_le_log hp hh
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow] at hl
  exact ⟨w,hw,norm_pos_iff.mp (hp.trans_le hh),hl⟩

private theorem scales_gap (he : 1 ≤ E) (ht : j < t)
    (hl : 20 * ((t:ℝ)+1) * E ≤ L) (hR : exp (-E) ≤ R) :
    5*exp (-L) ≤ R ∧
      E + (E+j*(L+log 4)) < t*(log (R-exp (-L)) - log (2*exp (-L))) := by
  have hj : (j:ℝ)+1 ≤ t := by exact_mod_cast ht
  have hj0 : (0:ℝ) ≤ j := by positivity
  have hm : (t:ℝ) ≤ t*E := by simpa using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg t)
  have hl' : E + 5 ≤ L := by linarith
  have hs : 5 * exp (-L) ≤ exp (-E) := by
    refine (log_le_iff_le_exp (by positivity)).mp ?_
    rw [log_mul (by positivity) (by positivity), log_exp]
    linarith only [hl', log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  have hg : exp (-E)/2 ≤ R-exp (-L) := by linarith [exp_pos (-L)]
  have hlg := log_le_log (by positivity) hg
  rw [log_div (by positivity) (by norm_num),log_exp] at hlg
  refine ⟨hs.trans hR, lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left (sub_le_sub hlg le_rfl) (Nat.cast_nonneg t))⟩
  rw [log_mul (by norm_num) (by positivity),log_exp]
  have hn : 0 ≤ L := by linarith
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₄ : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [he,hl,hj0,hj,hm,mul_le_mul_of_nonneg_right hj hn,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg t),mul_le_mul_of_nonneg_left h₄ hj0]

/-- A lower witness at each radius suffices in place of a specified derivative. -/
theorem witness_small_zeros (he : 1 ≤ E) (ht : j < t)
    (hl : 20 * ((t:ℝ)+1) * E ≤ L) (hR : exp (-E) ≤ R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ exp E)
    (h0 : f 0 ≠ 0)
    (hwitness : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
      ∃ w : ℂ, ‖w‖ ≤ ρ ∧ f w ≠ 0 ∧ -E + j*log ρ ≤ log ‖f w‖) :
    ∃ l : List ℂ, l.length < t ∧ (∀ z ∈ l, f z = 0 ∧ z ≠ 0 ∧ ‖z‖ < exp (-L)) ∧
      -log ‖f 0‖ ≤ 7*E + 3*t*(L+log 4) + (l.map fun z => log (exp (-L)/‖z‖)).sum := by
  obtain ⟨hr,hgap⟩ := scales_gap he ht hl hR
  have hp := exp_pos (-L)
  obtain ⟨w,hw,hw0,hwit⟩ := hwitness _
    (show 0 < exp (-L)/4 by positivity) (by linarith)
  rw [log_div hp.ne' (by norm_num),log_exp] at hwit
  obtain ⟨l,hlt,hroot,h⟩ := small_zeros hp hr hf hb h0 hw hw0 (by linarith) t hgap
  refine ⟨l,hlt,hroot,h.trans ?_⟩
  have hn : 0 ≤ L := le_trans (by have : 0 ≤ E := (by linarith); positivity) hl
  have hlg : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hh := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ t by exact_mod_cast ht.le) (add_nonneg hn hlg)
  linarith only [he,hh]

/-- Section 3, local archimedean inequality. The radius is exp(-L).
In the application one takes f to be the derivative of the implicit
graph. The logarithmic weights include all repeated divisions. -/
theorem jet_small_zeros (he : 1 ≤ E) (ht : j < t)
    (hl : 20 * ((t:ℝ)+1) * E ≤ L) (hR : exp (-E) ≤ R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ exp E)
    (h0 : f 0 ≠ 0) (hj : (j.factorial:ℝ)*exp (-E) ≤ ‖iteratedDeriv j f 0‖) :
    ∃ l : List ℂ, l.length < t ∧ (∀ z ∈ l, f z = 0 ∧ z ≠ 0 ∧ ‖z‖ < exp (-L)) ∧
      -log ‖f 0‖ ≤ 7*E + 3*t*(L+log 4) + (l.map fun z => log (exp (-L)/‖z‖)).sum := by
  exact witness_small_zeros he ht hl hR hf hb h0 fun _ => derivative_witness hf hj

end Schinzel.Arch
