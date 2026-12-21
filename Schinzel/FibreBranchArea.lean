module

public import Schinzel.FibreBranchMean
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/-!
# The area integral in the logarithmic strip

Discs centered on one period may protrude past its endpoints. Two
full horizontal periods cover them all. The estimate is integrated
in the vertical direction only after controlling each such period.
-/

namespace Schinzel
open Set Polynomial Real MeasureTheory

variable {G : Polynomial (ℂ[X])} {H U : ℝ} {L D : ℕ}

theorem strip_circleMap (t y : ℝ) :
    Complex.exp (Complex.measurableEquivRealProd.symm (t, y) * Complex.I) =
      circleMap 0 (exp (-y)) t := by
  have h : Complex.measurableEquivRealProd.symm (t, y) * Complex.I =
      ((-y : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
  rw [h, Complex.exp_add, circleMap, zero_add, Complex.ofReal_exp]

private theorem integral_two_periods {W : ℝ → ℝ} {A : ℝ}
    (hw : Integrable W) (hsub : ∀ t, W t ≠ 0 → t ∈ Ioc (-π) (π + 2*π))
    (hle : ∀ a : ℝ, (∫ t in a..a + 2*π, W t) ≤ A) :
    (∫ t, W t) ≤ 2 * A := by
  have hi (a b : ℝ) : IntervalIntegrable W volume a b :=
    intervalIntegrable_iff.mpr hw.integrableOn
  have h := hle (-π)
  rw [show -π + 2 * π = π by ring] at h
  have hzero (t : ℝ) (ht : t ∉ Ioc (-π) (π + 2*π)) : W t = 0 := by
    by_contra hn
    exact ht (hsub t hn)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π + 2*π),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ π) (hi π _), two_mul A]
  exact add_le_add h (hle π)

theorem fibre_area_bound (W : ℂ → ℝ)
    (hg : G ≠ 0) (hL : ∀ i, (G.coeff i).natDegree ≤ L)
    (hn : (∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, ‖(G.coeff i).coeff j‖) ≤ 1)
    (hc : ∀ i j, (G.coeff i).coeff j ≠ 0 → exp (-H) ≤ ‖(G.coeff i).coeff j‖)
    (hu : 0 ≤ U) (hw : Integrable W)
    (hsub : ∀ z, W z ≠ 0 → z.re ∈ Ioc (-π) (π + 2*π) ∧ z.im ∈ Ioc (-U) U)
    (h : ∀ z : ℂ, let f := G.map (evalRingHom (Complex.exp (z * Complex.I)))
                  f ≠ 0 → W z ≤ D * (f.roots.map fun y => |log ‖y‖|).sum) :
    (∫ z, W z) ≤ 4 * U * (D * (2 * π * (4 * (L * U) + 2 * H))) := by
  let F := W ∘ Complex.measurableEquivRealProd.symm
  have hi : Integrable F (volume.prod volume) :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hw
  have hzero (y : ℝ) (hy : y ∉ Ioc (-U) U) : (∫ t, F (t, y)) = 0 := by
    have hz (t : ℝ) : F (t, y) = 0 := by
      by_contra hh
      exact hy (hsub (Complex.measurableEquivRealProd.symm (t, y)) hh).2
    simp_rw [hz]
    exact integral_zero _ _
  let A := (D : ℝ) * (2 * π * (4 * (L * U) + 2 * H))
  have hhor : (fun y => ∫ t, F (t,y)) ≤ᵐ[volume.restrict (Icc (-U) U)] fun _ => 2 * A := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hi.prod_left_ae]
      with y hy hint
    refine integral_two_periods hint (fun t ht =>
      (hsub (Complex.measurableEquivRealProd.symm (t, y)) ht).1) ?_
    intro a
    have hlow : exp (-U) ≤ exp (-y) := exp_le_exp.mpr (neg_le_neg hy.2)
    have hhigh : exp (-y) ≤ exp U := exp_le_exp.mpr (neg_le.mpr hy.1)
    refine fibre_period_bound a _ hg hL hn hc hu hlow hhigh
      (intervalIntegrable_iff.mpr hint.integrableOn) ?_
    intro t
    have ht := h (Complex.measurableEquivRealProd.symm (t, y))
    rw [strip_circleMap] at ht
    exact ht
  have htot := intervalIntegral.integral_mono_ae_restrict (neg_le_self hu)
    (intervalIntegrable_iff.mpr hi.integral_prod_right.integrableOn) intervalIntegrable_const hhor
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_of_le
    (neg_le_self hu), setIntegral_eq_integral_of_forall_compl_eq_zero hzero] at htot
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  change (∫ z, F z ∂volume.prod volume) ≤ _
  rw [integral_prod_symm F hi]
  refine htot.trans_eq ?_
  unfold A
  ring

end Schinzel
