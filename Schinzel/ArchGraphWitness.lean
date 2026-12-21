module

public import Schinzel.ArchGraph
public import Schinzel.ArchScales

@[expose] public section

/-!
# Transferring a Taylor lower bound to the derivative of the graph

Cauchy's inequality on the horizontal slice gives a point where the
ordinate of the graph must be large. Apply the mean value inequality
to the graph on the same disc. This produces the witness used by the
local logarithmic estimate without a power series division.
-/

namespace Schinzel.Arch
open Metric Real

variable {f fx fy : ℂ → ℂ → ℂ} {M r E ρ : ℝ} {φ : ℂ → ℂ} {j : ℕ}

theorem ImplicitGraph.slope_witness (hg : ImplicitGraph f fx fy φ M r)
    (h : BidiscData f fx fy M) (hr : r ≤ 1)
    (hj : M * j.factorial * exp (-E) ≤ ‖iteratedDeriv j (fun z => f z 0) 0‖)
    (hρ : 0 < ρ) (hρr : ρ < r^2) :
    ∃ w : ℂ, ‖w‖ ≤ ρ ∧ deriv φ w ≠ 0 ∧
      -E + (↑(j-1:ℕ))*log ρ ≤ log ‖deriv φ w‖ := by
  have hm := h.pos
  have hf : DifferentiableOn ℂ (fun z => f z 0) (closedBall 0 ρ) :=
    fun z _ => (h.horizontal 0 z).differentiableAt.differentiableWithinAt
  obtain ⟨z,hz,hz'⟩ := cauchy_witness hρ le_rfl hf j
  have hz₀ : z ∈ closedBall (0:ℂ) ρ := mem_closedBall_zero_iff.mpr hz
  have hsub : closedBall (0:ℂ) ρ ⊆ ball 0 (r^2) := closedBall_subset_ball hρr
  have h₀ : (0:ℂ) ∈ closedBall (0:ℂ) ρ := mem_closedBall_self hρ.le
  have hr₀ := (norm_nonneg _).trans (hg.bound _ (hsub hz₀))
  have hρ1 : ρ ≤ 1 := hρr.le.trans (pow_le_one₀ hr₀ hr)
  have hφ := h.slice_bound (hz.trans hρ1) ((hg.bound _ (hsub hz₀)).trans hr) (hg.eqn _ (hsub hz₀))
  have hcont := ((hg.diff.deriv isOpen_ball).mono hsub).continuousOn.norm
  obtain ⟨w,hw,hmax⟩ := (isCompact_closedBall (0:ℂ) ρ).exists_isMaxOn ⟨0,h₀⟩ hcont
  have hmv := (convex_closedBall (0:ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => hg.diff.differentiableAt (isOpen_ball.mem_nhds (hsub hv)))
    (fun v hv => hmax hv) h₀ hz₀
  rw [hg.origin,sub_zero,sub_zero] at hmv
  have hf' : ‖f z 0‖ ≤ M * (‖deriv φ w‖ * ρ) :=
    hφ.trans (mul_le_mul_of_nonneg_left (hmv.trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) hm.le)
  have hj' : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hpow : ρ^(j-1) * ρ ≤ ρ^j := by
    cases j with
    | zero => simpa using hρ1
    | succ k => rw [Nat.succ_sub_one,pow_succ]
  have hh : exp (-E)*ρ^(j-1) ≤ ‖deriv φ w‖ := by
    apply le_of_mul_le_mul_right _ (show 0 < M * (j.factorial:ℝ) * ρ by positivity)
    calc
      _ = (M * j.factorial * exp (-E)) * (ρ^(j-1) * ρ) := by ring
      _ ≤ ‖iteratedDeriv j (fun z => f z 0) 0‖ * ρ^j :=
        mul_le_mul hj hpow (by positivity) (norm_nonneg _)
      _ ≤ _ := hz'.trans ((mul_le_mul_of_nonneg_left hf' hj'.le).trans (le_of_eq (by ring)))
  have hp : 0 < exp (-E)*ρ^(j-1) := by positivity
  have hl := log_le_log hp hh
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow] at hl
  exact ⟨w,mem_closedBall_zero_iff.mp hw,norm_pos_iff.mp (hp.trans_le hh),hl⟩

end Schinzel.Arch
