module

public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-!
# Area mean values on a complex disc

Integrating the circle mean over the radius gives the area mean.
A disc centered at a point in the inner disc lies inside the larger
one. Applying this to the real harmonic logarithm gives a uniform
bound even when different branches attain their maxima at different
points of the inner disc.
-/

namespace Schinzel
open Set Metric MeasureTheory InnerProductSpace Real

variable {c z : ℂ} {r : ℝ} {f : ℂ → ℝ}

private theorem disc_polar_eq (hf : ContinuousOn f (closedBall c r)) :
    (∫ x in ball c r, f x) =
      ∫ s in Ioo 0 r, ∫ θ in Ioo (-π) π, s * f (circleMap c s θ) := by
  let W := fun p : ℝ × ℝ => c + Complex.polarCoord.symm p
  let F := fun p : ℝ × ℝ => p.1 * f (W p)
  have hd (p : ℝ × ℝ) : dist (W p) c = |p.1| := by
    unfold W
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm]
  have he (p : ℝ × ℝ) :
      p.1 • (ball c r).indicator f (W p) = {p : ℝ × ℝ | |p.1| < r}.indicator F p := by
    simp only [indicator, mem_ball, hd, mem_ofPred_eq, smul_eq_mul, F]
    split <;> simp
  have hs : Complex.polarCoord.target ∩ {p : ℝ × ℝ | |p.1| < r} =
      Ioo 0 r ×ˢ Ioo (-π) π := by
    ext p
    simp only [Complex.polarCoord_target, mem_inter_iff, mem_prod, mem_Ioi, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨⟨h, h'⟩, h''⟩
      exact ⟨⟨h, by rwa [abs_of_pos h] at h''⟩, h'⟩
    · rintro ⟨⟨h, h'⟩, h''⟩
      exact ⟨⟨h, h''⟩, by rwa [abs_of_pos h]⟩
  have hw : Continuous W := by
    simp only [W, Complex.polarCoord_symm_apply]
    fun_prop
  have hcont : ContinuousOn F (Icc 0 r ×ˢ Icc (-π) π) := by
    refine continuous_fst.continuousOn.mul (hf.comp hw.continuousOn ?_)
    intro p hp
    rw [mem_closedBall, hd, abs_of_nonneg hp.1.1]
    exact hp.1.2
  have hint : IntegrableOn F (Ioo 0 r ×ˢ Ioo (-π) π) volume :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [← integral_indicator measurableSet_ball, ← integral_add_left_eq_self _ c,
    ← Complex.integral_comp_polarCoord_symm]
  change (∫ p in Complex.polarCoord.target, p.1 • (ball c r).indicator f (W p)) = _
  simp_rw [he]
  rw [setIntegral_indicator (measurableSet_lt (continuous_fst.abs.measurable) measurable_const), hs,
    Measure.volume_eq_prod, setIntegral_prod F hint]
  simp only [F, W, Complex.polarCoord_symm_apply, circleMap, Complex.exp_ofReal_mul_I]

theorem harmonic_integral_disc (hr : 0 < r) (hf : HarmonicOnNhd f (closedBall c r)) :
    (∫ x in ball c r, f x) = π * r ^ 2 * f c := by
  have hmean (s : ℝ) (hs : s ∈ Ioo 0 r) :
      (∫ θ in Ioo (-π) π, s * f (circleMap c s θ)) = s * (2 * π * f c) := by
    have h : HarmonicOnNhd f (closedBall c |s|) := fun x hx =>
      hf x (closedBall_subset_closedBall (by rw [abs_of_pos hs.1]; exact hs.2.le) hx)
    have hper : Function.Periodic (fun t => f (circleMap c s t)) (2 * π) :=
      fun t => by simp [periodic_circleMap c s t]
    have hi := h.circleAverage_eq (R := s)
    rw [circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ two_pi_pos.ne'] at hi
    have hshift := hper.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at hshift
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π), hshift, hi]
  rw [disc_polar_eq hf.continuousOn, setIntegral_congr_fun measurableSet_Ioo hmean,
    integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_id]
  ring

theorem harmonic_disc_bound {R : ℝ} (hr : 0 < r) (hf : HarmonicOnNhd f (closedBall c R))
    (hz : z ∈ closedBall c (R-r)) :
    π * r ^ 2 * |f z| ≤ ∫ x in ball c R, |f x| := by
  have hsub : closedBall z r ⊆ closedBall c R := by
    intro x hx
    exact (dist_triangle x z c).trans ((add_le_add (mem_closedBall.mp hx)
      (mem_closedBall.mp hz)).trans_eq (by ring : r + (R-r) = R))
  have hsub' : ball z r ⊆ ball c R := by
    intro x hx
    exact (dist_triangle x z c).trans_lt ((add_lt_add_of_lt_of_le (mem_ball.mp hx)
      (mem_closedBall.mp hz)).trans_eq (by ring : r + (R-r) = R))
  have hz' : HarmonicOnNhd f (closedBall z r) := fun x hx => hf x (hsub hx)
  have h := norm_integral_le_integral_norm (μ := volume.restrict (ball z r)) f
  simp only [Real.norm_eq_abs, harmonic_integral_disc hr hz', abs_mul, abs_of_pos pi_pos,
    abs_of_nonneg (sq_nonneg r)] at h
  have hi : IntegrableOn (fun x => |f x|) (ball c R) :=
    (hf.continuousOn.abs.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  exact h.trans (setIntegral_mono_set hi (Filter.Eventually.of_forall (fun x => abs_nonneg _))
    (Filter.Eventually.of_forall (fun _ => @hsub' _)))

end Schinzel
