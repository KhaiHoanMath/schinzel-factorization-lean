module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Propagating an approximation from the diameter of a disc

Multiply the error by a zero-free exponential before using the maximum
modulus principle on a closed half-disc. This gives a two-constants
estimate without taking the logarithm of a function which can vanish.
-/

namespace Schinzel
open Metric Set

variable {D : ℂ → ℂ} {A E S : ℝ} {z : ℂ}

private theorem fibre_half_disc (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hd : DifferentiableOn ℂ D (closedBall 0 1)) (hAE : 0 ≤ A + E)
    (hb : ∀ w, ‖w‖ ≤ 1 → ‖D w‖ ≤ Real.exp E)
    (hr : ∀ w : ℂ, ‖w‖ ≤ 1 → w.im = 0 → ‖D w‖ ≤ Real.exp (-A))
    (hz : ‖z‖ ≤ 1) (hs : 0 ≤ σ * z.im) :
    ‖D z‖ ≤ Real.exp (-A + (A+E) * (z.re^2 - z.im^2 + 2*σ*z.im)) := by
  let U := closedBall (0 : ℂ) 1 ∩ {w : ℂ | 0 ≤ σ * w.im}
  have hc : IsClosed U :=
    isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))
  have hu : Bornology.IsBounded U :=
    isBounded_closedBall.subset inter_subset_left
  let f (w : ℂ) := Complex.exp (-((A+E : ℝ) : ℂ) *
    (w*w - 2*σ*Complex.I*w))
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hD : DiffContOnCl ℂ (fun w => D w * f w) U :=
    hc.diffContOnCl_iff.mpr ((hd.mono inter_subset_left).mul hf.differentiableOn)
  have iff (w : ℂ) : ‖D w * f w‖ ≤ Real.exp (-A) ↔
      ‖D w‖ ≤ Real.exp (-A + (A+E) * (w.re^2 - w.im^2 + 2*σ*w.im)) := by
    have he : ‖f w‖ = Real.exp (-((A+E) * (w.re^2 - w.im^2 + 2*σ*w.im))) := by
      unfold f
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, Complex.mul_im]
      ring
    rw [norm_mul, he, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      Real.exp_add]
  apply (iff z).mp
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hu hD ?_
    (subset_closure (show z ∈ U from ⟨mem_closedBall_zero_iff.mpr hz, hs⟩))
  intro w hw
  apply (iff w).mpr
  have hwU : w ∈ U := hc.closure_eq ▸ frontier_subset_closure hw
  have hn := mem_closedBall_zero_iff.mp hwU.1
  have hy : 0 ≤ σ * w.im := hwU.2
  rcases hy.eq_or_lt with hy | hy
  · have hw₀ : w.im = 0 := by rcases hσ with rfl | rfl <;> linarith
    refine (hr w hn hw₀).trans (Real.exp_le_exp.mpr ?_)
    rw [hw₀]
    simpa using mul_nonneg hAE (sq_nonneg w.re)
  · have he : ‖w‖ = 1 := by
      refine hn.eq_or_lt.resolve_right fun hlt => hw.2 ?_
      let V := ball (0 : ℂ) 1 ∩ {u : ℂ | 0 < σ * u.im}
      have ho : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
      exact mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (ho.mem_nhds ⟨mem_ball_zero_iff.mpr hlt,hy⟩)
          fun _ ht => ⟨ball_subset_closedBall ht.1, (show 0 < σ * _ from ht.2).le⟩)
    have hsq : w.re * w.re + w.im * w.im = 1 := by
      simpa [Complex.normSq_apply, he] using Complex.normSq_eq_norm_sq w
    have hi := abs_le.mp ((Complex.abs_im_le_norm w).trans hn)
    have hl : 1 ≤ w.re^2 - w.im^2 + 2*σ*w.im := by
      rcases hσ with rfl | rfl <;> nlinarith [hi.1, hi.2]
    exact (hb w hn).trans (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left hl hAE]))

/-- The two half-discs together, with a single bound independent of the sign
of the imaginary part. -/
theorem fibre_approx_barrier
    (hd : DifferentiableOn ℂ D (closedBall 0 1)) (hAE : 0 ≤ A + E)
    (hb : ∀ w, ‖w‖ ≤ 1 → ‖D w‖ ≤ Real.exp E)
    (hr : ∀ w : ℂ, ‖w‖ ≤ 1 → w.im = 0 → ‖D w‖ ≤ Real.exp (-A))
    (hz : ‖z‖ ≤ 1) :
    ‖D z‖ ≤ Real.exp (-A + (A+E) * (z.re^2 - z.im^2 + 2*|z.im|)) := by
  rcases le_total 0 z.im with hs | hs
  · simpa [abs_of_nonneg hs] using
      fibre_half_disc 1 (.inl rfl) hd hAE hb hr hz (by simpa)
  · simpa [abs_of_nonpos hs] using
      fibre_half_disc (-1) (.inr rfl) hd hAE hb hr hz (by simpa)

/-- A real error of exp(-3S) gives error exp(-S) near the centre.
The allowed bound on the whole disc is exp(S). -/
theorem fibre_approx_disc
    (hd : DifferentiableOn ℂ D (closedBall 0 1)) (hS : 0 ≤ S)
    (hb : ∀ w, ‖w‖ ≤ 1 → ‖D w‖ ≤ Real.exp S)
    (hr : ∀ w : ℂ, ‖w‖ ≤ 1 → w.im = 0 → ‖D w‖ ≤ Real.exp (-(3*S)))
    (hz : ‖z‖ ≤ 1/8) : ‖D z‖ ≤ Real.exp (-S) := by
  refine (fibre_approx_barrier hd (by positivity) hb hr (show ‖z‖ ≤ 1 by linarith)).trans
    (Real.exp_le_exp.mpr ?_)
  have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
  have hy := (Complex.abs_im_le_norm _).trans hz
  have hl : z.re^2 - z.im^2 + 2*|z.im| ≤ 1/2 := by nlinarith [hx.1,hx.2]
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 3*S + S by positivity)]

end Schinzel
