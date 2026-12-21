module

public import Schinzel.ArchFixedPoint

@[expose] public section

/-!
# Estimates for a family of implicit equations

Only two first derivatives and a Lipschitz bound for the transverse
derivative enter the estimates. We state the chain rule in the
form needed when restricting a function to a holomorphic graph.
-/

namespace Schinzel.Arch
open Metric

variable {f fx fy : ℂ → ℂ → ℂ} {M r : ℝ}

/-- Differential data on the unit bidisc. -/
structure BidiscData (f fx fy : ℂ → ℂ → ℂ) (M : ℝ) : Prop where
  pos : 0 < M
  curve : ∀ (φ : ℂ → ℂ) (z : ℂ), DifferentiableAt ℂ φ z →
    HasDerivAt (fun s => f s (φ s)) (fx z (φ z) + fy z (φ z) * deriv φ z) z
  vertical : ∀ (z w : ℂ), HasDerivAt (f z) (fy z w) w
  boundX : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖fx z w‖ ≤ M
  boundY : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖fy z w‖ ≤ M
  changeY : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
    ‖fy z w - fy 0 0‖ ≤ M * (‖z‖ + ‖w‖)

theorem disc_mean_value {g g' : ℂ → ℂ} {R : ℝ} {z w : ℂ}
    (hd : ∀ x : ℂ, HasDerivAt g (g' x) x)
    (hb : ∀ x : ℂ, ‖x‖ ≤ R → ‖g' x‖ ≤ M) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖g z - g w‖ ≤ M * ‖z - w‖ := by
  exact (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hd x).differentiableAt)
    (fun x hx => by rw [(hd x).deriv]; exact hb _ (mem_closedBall_zero_iff.mp hx))
    (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)

namespace BidiscData

variable (h : BidiscData f fx fy M) {z w v : ℂ}
include h

theorem horizontal (w z : ℂ) : HasDerivAt (fun x => f x w) (fx z w) z := by
  simpa using h.curve (fun _ => w) z (differentiableAt_const _)

theorem horizontal_bound (h0 : f 0 0 = 0) (hz : ‖z‖ ≤ 1) : ‖f z 0‖ ≤ M * ‖z‖ := by
  have hz₀ : ‖(0:ℂ)‖ ≤ 1 := by simp
  simpa only [h0, sub_zero] using
    disc_mean_value (h.horizontal 0) (fun x hx => h.boundX x _ hx hz₀) hz hz₀

theorem slice_bound (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (he : f z w = 0) :
    ‖f z 0‖ ≤ M * ‖w‖ := by
  simpa only [he,sub_zero,zero_sub,norm_neg] using
    disc_mean_value (h.vertical z) (h.boundY z · hz) (show ‖(0:ℂ)‖ ≤ 1 by simp) hw

theorem transverse_bound (hsmall : 8*M*r ≤ ‖fy 0 0‖) (hr : r ≤ 1)
    (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) : ‖fy z w - fy 0 0‖ ≤ ‖fy 0 0‖/2 := by
  refine (h.changeY _ _ (hz.trans hr) (hw.trans hr)).trans ?_
  have h' := mul_le_mul_of_nonneg_left (add_le_add hz hw) h.pos.le
  linarith only [hsmall,h',norm_nonneg (fy 0 0)]

theorem lower_bound (hsmall : 8*M*r ≤ ‖fy 0 0‖) (hr : r ≤ 1)
    (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) : ‖fy 0 0‖/2 ≤ ‖fy z w‖ := by
  have hn := norm_sub_norm_le (fy 0 0) (fy z w)
  rw [norm_sub_rev] at hn
  linarith only [hn,h.transverse_bound hsmall hr hz hw]

/-- The first Newton step, always using the derivative at the origin. -/
noncomputable def step (f fy : ℂ → ℂ → ℂ) (z w : ℂ) : ℂ :=
  w - f z w / fy 0 0

theorem step_contract (hsmall : 8*M*r ≤ ‖fy 0 0‖) (hr₀ : 0 < r) (hr : r ≤ 1)
    (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖step f fy z w - step f fy z v‖ ≤ 1/2 * ‖w-v‖ := by
  have hm := h.pos
  have hp : 0 < ‖fy 0 0‖ := lt_of_lt_of_le (by positivity) hsmall
  have hd (x : ℂ) : HasDerivAt (step f fy z) (1 - fy z x / fy 0 0) x :=
    (hasDerivAt_id' _).sub ((h.vertical z x).div_const _)
  refine disc_mean_value hd (fun x hx => ?_) hw hv
  rw [← div_self (norm_pos_iff.mp hp), ← sub_div, norm_div, norm_sub_rev, div_le_iff₀ hp]
  linarith only [h.transverse_bound hsmall hr hz hx]

theorem step_maps (h0 : f 0 0 = 0) (hsmall : 8*M*r ≤ ‖fy 0 0‖)
    (hr₀ : 0 < r) (hr : r ≤ 1) (hz : ‖z‖ ≤ r^2) :
    Set.MapsTo (step f fy z) (closedBall 0 r) (closedBall 0 r) := by
  have hm := h.pos
  have hp : 0 < ‖fy 0 0‖ := lt_of_lt_of_le (by positivity) hsmall
  have hz' := hz.trans (pow_le_of_le_one hr₀.le hr (by decide))
  have ht : ‖step f fy z 0‖ ≤ r / 8 := by
    rw [step,zero_sub,norm_neg,norm_div,div_le_iff₀ hp]
    refine (h.horizontal_bound h0 (hz'.trans hr)).trans ?_
    refine (mul_le_mul_of_nonneg_left hz hm.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hsmall hr₀.le]
  intro w hw
  rw [mem_closedBall_zero_iff] at hw ⊢
  have hs := h.step_contract hsmall hr₀ hr hz' hw (show ‖(0:ℂ)‖ ≤ r by simpa using hr₀.le)
  rw [sub_zero] at hs
  linarith only [hs, ht, hw, hr₀, norm_sub_norm_le (step f fy z w) (step f fy z 0)]

end BidiscData
end Schinzel.Arch
