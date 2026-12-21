module

public import Schinzel.ArchBidisc

@[expose] public section

/-!
# A quantitative holomorphic implicit graph

Let m be the norm of the transverse derivative at the origin.
On a parameter disc of radius r², with 8 M r ≤ m, the zero through
the origin is a graph of slope at most 2 M / m.
-/

namespace Schinzel.Arch
open Metric Filter
open scoped Topology

variable {f fx fy : ℂ → ℂ → ℂ} {M r : ℝ} {φ : ℂ → ℂ}

/-- The simultaneous conclusions on the disc where the graph is defined. -/
structure ImplicitGraph (f fx fy : ℂ → ℂ → ℂ) (φ : ℂ → ℂ) (M r : ℝ) : Prop where
  diff : DifferentiableOn ℂ φ (ball 0 (r^2))
  origin : φ 0 = 0
  bound : ∀ z ∈ ball 0 (r^2), ‖φ z‖ ≤ r
  eqn : ∀ z ∈ ball 0 (r^2), f z (φ z) = 0
  lower : ∀ z ∈ ball 0 (r^2), ‖fy 0 0‖/2 ≤ ‖fy z (φ z)‖
  implicit : ∀ z ∈ ball 0 (r^2), fx z (φ z) + fy z (φ z) * deriv φ z = 0
  slope : ∀ z ∈ ball 0 (r^2), ‖deriv φ z‖ ≤ 2*M/‖fy 0 0‖
  growth : ∀ z ∈ ball 0 (r^2), ‖φ z‖ ≤ 2*M/‖fy 0 0‖ * ‖z‖

namespace BidiscData
variable (h : BidiscData f fx fy M)
include h

theorem implicit_deriv {R : ℝ} (hd : DifferentiableOn ℂ φ (ball 0 R))
    (he : ∀ z ∈ ball 0 R, f z (φ z) = 0) (z : ℂ) (hz : z ∈ ball 0 R) :
    fx z (φ z) + fy z (φ z) * deriv φ z = 0 := by
  have hh := isOpen_ball.mem_nhds hz
  have hc := h.curve φ z (hd.differentiableAt hh)
  have hg : (fun s => (0:ℂ)) =ᶠ[𝓝 z] (fun s => f s (φ s)) := by
    filter_upwards [hh] with s hs
    exact (he s hs).symm
  exact (hc.congr_of_eventuallyEq hg).unique (hasDerivAt_const _ _)

theorem implicit_graph (h0 : f 0 0 = 0) (hsmall : 8*M*r ≤ ‖fy 0 0‖)
    (hr₀ : 0 < r) (hr : r ≤ 1) :
    ∃ φ : ℂ → ℂ, ImplicitGraph f fx fy φ M r := by
  have hm := h.pos
  have hp : 0 < ‖fy 0 0‖ := lt_of_lt_of_le (by positivity) hsmall
  have hz₀ : (0:ℂ) ∈ ball (0:ℂ) (r^2) := mem_ball_self (by positivity)
  have hz' (z : ℂ) (hz : z ∈ ball 0 (r^2)) : ‖z‖ ≤ r :=
    (mem_ball_zero_iff.mp hz).le.trans (pow_le_of_le_one hr₀.le hr (by decide))
  have hd : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 (r^2)) →
      DifferentiableOn ℂ (fun z => step f fy z (ψ z)) (ball 0 (r^2)) := by
    intro ψ hψ z hz
    have hz' := hψ.differentiableAt (isOpen_ball.mem_nhds hz)
    exact (hz'.sub ((h.curve ψ z hz').differentiableAt.div_const _)).differentiableWithinAt
  obtain ⟨φ,hφ,hfix⟩ := analytic_fixed_point hr₀.le isOpen_ball
    (fun z hz => h.step_maps h0 hsmall hr₀ hr (mem_ball_zero_iff.mp hz).le)
    (fun z hz w hw v hv => h.step_contract hsmall hr₀ hr (hz' z hz)
      (mem_closedBall_zero_iff.mp hw) (mem_closedBall_zero_iff.mp hv)) hd
  have hb (z : ℂ) (hz : z ∈ ball 0 (r^2)) := (hfix z hz).1
  have he (z : ℂ) (hz : z ∈ ball 0 (r^2)) : f z (φ z) = 0 := by
    have hs := (hfix z hz).2
    rw [step,sub_eq_self] at hs
    exact (div_eq_zero_iff.mp hs).resolve_right (norm_pos_iff.mp hp)
  have hφ₀ : φ 0 = 0 := by
    have hz := hz' 0 hz₀
    have hh := h.step_contract hsmall hr₀ hr hz (hb 0 hz₀) hz
    rw [(hfix 0 hz₀).2, show step f fy 0 0 = 0 by simp [step,h0],sub_zero] at hh
    exact norm_le_zero_iff.mp (by linarith)
  have hl (z : ℂ) (hz : z ∈ ball 0 (r^2)) := h.lower_bound hsmall hr (hz' z hz) (hb z hz)
  have hi := h.implicit_deriv hφ he
  have hs (z : ℂ) (hz : z ∈ ball 0 (r^2)) : ‖deriv φ z‖ ≤ 2*M/‖fy 0 0‖ := by
    have hi' : fy z (φ z) * deriv φ z = -fx z (φ z) := by
      linear_combination hi z hz
    have hb' := h.boundX _ _ ((hz' z hz).trans hr) ((hb z hz).trans hr)
    have hx := congrArg norm hi'
    rw [norm_neg,norm_mul] at hx
    rw [le_div_iff₀ hp]
    linarith only [hb',hx,mul_le_mul_of_nonneg_right (hl z hz) (norm_nonneg (deriv φ z))]
  refine ⟨φ,hφ,hφ₀,hb,he,hl,hi,hs,fun z hz => ?_⟩
  have hh := (convex_ball (0:ℂ) (r^2)).norm_image_sub_le_of_norm_deriv_le
    (fun s h => hφ.differentiableAt (isOpen_ball.mem_nhds h)) hs hz₀ hz
  simpa only [hφ₀,sub_zero] using hh

end BidiscData
end Schinzel.Arch
