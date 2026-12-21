module

public import Schinzel.ArchDivision

@[expose] public section

/-!
# A local substitute for Jensen's formula

The proof successively divides by linear factors. Each division costs
at most 1/(R-r) on the original disc and improves a lower bound near
the centre by a factor of at least 1/(2r). Thus the witness itself
bounds the number of divisions. Once no zeros remain in the small
disc we can use a holomorphic logarithm. The returned list counts
repeated divisions at the same point separately.
-/

namespace Schinzel.Arch
open Metric Real

variable {f : ℂ → ℂ} {a w : ℂ} {M R r K : ℝ}

private theorem witness_after_division (hr : 0 < r) (ha : ‖a‖ < r) (hfa : f a = 0)
    (hw : ‖w‖ ≤ r/4) (hn : f w ≠ 0) (hwit : -K ≤ log ‖f w‖) :
    dslope f a w ≠ 0 ∧ -(K + log (2*r)) ≤ log ‖dslope f a w‖ := by
  rw [← remove_eq hfa w] at hn hwit
  have hz := left_ne_zero_of_mul hn
  have hg := right_ne_zero_of_mul hn
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hg)] at hwit
  have hsub := log_le_log (norm_pos_iff.mpr hz)
    ((norm_sub_le w a).trans (show ‖w‖ + ‖a‖ ≤ 2*r by linarith))
  exact ⟨hg,by linarith⟩

/-- A local logarithmic estimate on a disc. Every entry in the list is
a nonzero root in the open disc of radius r. -/
theorem small_zeros (hr : 0 < r) (hR : 5*r ≤ R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ exp M) (h0 : f 0 ≠ 0)
    (hw : ‖w‖ ≤ r/4) (hn : f w ≠ 0) (hwit : -K ≤ log ‖f w‖)
    (t : ℕ) (ht : M + K < t * (log (R-r) - log (2*r))) :
    ∃ l : List ℂ, l.length < t ∧ (∀ z ∈ l, f z = 0 ∧ z ≠ 0 ∧ ‖z‖ < r) ∧
      -log ‖f 0‖ ≤ 2*M + 3*K + 2 + (l.map fun z => log (r / ‖z‖)).sum := by
  have hrR : r < R := by linarith
  induction t generalizing f M K with
  | zero =>
    have hz := hb w (mem_closedBall_zero_iff.mpr (by linarith))
    have hh := (log_le_iff_le_exp (norm_pos_iff.mpr hn)).mpr hz
    rw [Nat.cast_zero, zero_mul] at ht
    linarith
  | succ t ih =>
    by_cases hne : ∀ z ∈ ball (0:ℂ) r, f z ≠ 0
    · have hs : ball (0:ℂ) r ⊆ closedBall 0 R :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall hrR.le)
      have h := zero_free_compare hr (hf.mono hs) (fun z hz => hb z (hs hz)) hne hw
      refine ⟨[], Nat.succ_pos _, by simp, ?_⟩
      simp only [List.map_nil, List.sum_nil, add_zero]
      linarith
    push Not at hne
    obtain ⟨a,ha,hfa⟩ := hne
    have han : a ≠ 0 := by rintro rfl; exact h0 hfa
    have ha' := mem_ball_zero_iff.mp ha
    obtain ⟨hg,hb'⟩ := remove_bound ha'.le hrR hfa hf hb
    obtain ⟨hn',hwit'⟩ := witness_after_division hr ha' hfa hw hn hwit
    have hd : exp M / (R-r) = exp (M-log (R-r)) := by
      rw [exp_sub, exp_log (sub_pos.mpr hrR)]
    simp_rw [hd] at hb'
    have h0' : dslope f a 0 ≠ 0 :=
      right_ne_zero_of_mul ((remove_eq hfa 0).trans_ne h0)
    rw [Nat.cast_succ] at ht
    obtain ⟨l,hl,hroot,hloss⟩ := ih hg hb' h0' hn' hwit' (by linarith)
    refine ⟨a::l,Nat.succ_lt_succ hl,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨hfa, han, ha'⟩
      · obtain ⟨he,hnz,hz'⟩ := hroot z hz
        exact ⟨by rw [← remove_eq hfa z,he,mul_zero],hnz,hz'⟩
    · have hgap := log_le_log (by positivity : 0 < 2*(2*r))
        (show 2*(2*r) ≤ R-r by linarith)
      rw [log_mul (by norm_num) (by positivity)] at hgap
      have hlg : log (2*r) = log 2 + log r := log_mul (by norm_num) hr.ne'
      rw [← remove_eq hfa 0, zero_sub, norm_mul, norm_neg,
        log_mul (norm_ne_zero_iff.mpr han) (norm_ne_zero_iff.mpr h0'),
        List.map_cons, List.sum_cons, log_div hr.ne' (norm_ne_zero_iff.mpr han)]
      linarith only [hgap, hlg, hloss, log_pos (by norm_num : (1:ℝ) < 2)]

end Schinzel.Arch
