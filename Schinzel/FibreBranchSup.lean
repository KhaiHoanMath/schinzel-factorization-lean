module

public import Schinzel.FibreBranchArea
public import Schinzel.FibreDiscSup

@[expose] public section

/-!
# The total logarithmic size of the selected branches

An explicit form of the estimate ∑ A ≤ C/w from Section 4.4.
At each point the selected branches in one disc are distinct roots of
the same polynomial. Other discs through the point add only a bounded
multiplicity. All discs are allowed to cross the endpoints of a period.
-/

namespace Schinzel
open Real Polynomial Set Metric MeasureTheory
open scoped Classical

variable {ι κ : Type*} {G : Polynomial (ℂ[X])} {H w : ℝ} {L D : ℕ}

private theorem disc_subset_strip {c z : ℂ} (hw : 0 < w) (hπ : 8*w ≤ π)
    (hc : c.re ∈ Icc 0 (2*π) ∧ c.im = 0) (hz : z ∈ ball c (6*w)) :
    z.re ∈ Ioc (-π) (π + 2*π) ∧ z.im ∈ Ioc (-(8*w)) (8*w) := by
  have h₁ := abs_lt.mp ((Complex.abs_re_le_norm (z - c)).trans_lt (mem_ball_iff_norm.mp hz))
  have h₂ := abs_lt.mp ((Complex.abs_im_le_norm (z - c)).trans_lt (mem_ball_iff_norm.mp hz))
  rw [Complex.sub_re] at h₁
  rw [Complex.sub_im, hc.2, sub_zero] at h₂
  obtain ⟨ha, hb⟩ := hc.1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem branch_sumlogs
    (hg : G ≠ 0) (hL : ∀ i, (G.coeff i).natDegree ≤ L)
    (hn : (∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, ‖(G.coeff i).coeff j‖) ≤ 1)
    (hc : ∀ i j, (G.coeff i).coeff j ≠ 0 → exp (-H) ≤ ‖(G.coeff i).coeff j‖)
    (hw : 0 < w) (hπ : 8*w ≤ π)
    (T : Finset κ) (s : κ → Finset ι) (c : κ → ℂ) (y : κ → ι → ℂ → ℂ)
    (hcen : ∀ i ∈ T, (c i).re ∈ Icc 0 (2*π) ∧ (c i).im = 0)
    (hov : ∀ z, (T.filter fun i => z ∈ ball (c i) (8*w)).card ≤ D)
    (ha : ∀ i ∈ T, ∀ j ∈ s i, AnalyticOnNhd ℂ (y i j) (ball (c i) (8*w)))
    (hne : ∀ i ∈ T, ∀ j ∈ s i, ∀ z ∈ ball (c i) (8*w), y i j z ≠ 0)
    (hinj : ∀ i ∈ T, ∀ z ∈ ball (c i) (8*w), Set.InjOn (fun j => y i j z) (s i))
    (hz : ∀ i ∈ T, ∀ j ∈ s i, ∀ z ∈ ball (c i) (8*w),
      (G.map (evalRingHom (Complex.exp (z * Complex.I)))).eval (y i j z) = 0) :
    w * (∑ i ∈ T, ∑ j ∈ s i, branchLogSup (c i) w (y i j)) ≤
      16 * D * (4 * (L * (8*w)) + 2 * H) := by
  let h := fun i j => branchLogMass (c i) w (y i j)
  let W := fun z => ∑ i ∈ T, ∑ j ∈ s i, h i j z
  let active := fun z => T.filter fun i => z ∈ ball (c i) (6*w)
  have hact (z : ℂ) : W z = ∑ i ∈ active z, ∑ j ∈ s i, |log ‖y i j z‖| := by
    unfold W active
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hm : z ∈ ball (c i) (6*w) <;> simp [h, branchLogMass, hm]
  have hsub (z : ℂ) (hwz : W z ≠ 0) :
      z.re ∈ Ioc (-π) (π + 2*π) ∧ z.im ∈ Ioc (-(8*w)) (8*w) := by
    rw [hact] at hwz
    obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwz
    obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hi
    exact disc_subset_strip hw hπ (hcen i hi) hm
  have hpt (z : ℂ) :
      let f := G.map (evalRingHom (Complex.exp (z * Complex.I)))
      f ≠ 0 → W z ≤ D * (f.roots.map fun q => |log ‖q‖|).sum := by
    intro f hf
    have hsm : active z ⊆ T.filter fun i => z ∈ ball (c i) (8*w) :=
      fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
        ball_subset_ball (by linarith : 6*w ≤ 8*w) (Finset.mem_filter.mp hi).2⟩
    have hm (i : κ) (hi : i ∈ active z) := Finset.mem_filter.mp (hsm hi)
    rw [hact]
    exact sum_abs_log_selections _ _ (fun i j => y i j z)
      ((Finset.card_le_card hsm).trans (hov z)) hf
      (fun i hi => hinj i (hm i hi).1 _ (hm i hi).2)
      (fun i hi j hj => hz i (hm i hi).1 j hj _ (hm i hi).2)
  have hint (i : κ) (hi : i ∈ T) (j : ι) (hj : j ∈ s i) : Integrable (h i j) :=
    branchLogMass_integrable hw (ha i hi j hj) (hne i hi j hj)
  have hrow (i : κ) (hi : i ∈ T) : Integrable (fun z => ∑ j ∈ s i, h i j z) :=
    integrable_finsetSum _ (hint i hi)
  have harea := fibre_area_bound W hg hL hn hc (by positivity : 0 ≤ 8*w)
    (integrable_finsetSum T hrow) hsub hpt
  have hcost :
      π * (2*w)^2 * (∑ i ∈ T, ∑ j ∈ s i, branchLogSup (c i) w (y i j)) ≤ ∫ z, W z := by
    unfold W
    rw [Finset.mul_sum, integral_finsetSum T hrow]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum, integral_finsetSum _ (hint i hi)]
    exact Finset.sum_le_sum fun j hj => branchLogSup_bound hw (ha i hi j hj) (hne i hi j hj)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * π * w)
  linarith only [hcost.trans harea]

end Schinzel
