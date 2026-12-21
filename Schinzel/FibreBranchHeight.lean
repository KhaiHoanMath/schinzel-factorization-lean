module

public import Schinzel.FibreBranchSup
public import Schinzel.FibreNormalized

@[expose] public section

/-!
# The branch bound in terms of the original height

The branches belong to a factor F, but the height in the estimate is
that of G. We normalize the entire equation, and retain the coefficient
bounds uniformly for every branch of F.
-/

namespace Schinzel
open Real Polynomial Set Metric
open scoped Classical

variable {ι κ K : Type*} [Field K] [NumberField K]
    {G F : Polynomial (K[X])} {w : ℝ} {L D : ℕ}

/-- The analytic estimate depends on the height of G, even if the
selected branches are obtained from a divisor of G. -/
theorem branch_sumlogs_height (φ : K →+* ℂ)
    (hg : G ≠ 0) (hL : ∀ i, (G.coeff i).natDegree ≤ L) (hdvd : F ∣ G)
    (hw : 0 < w) (hπ : 8*w ≤ π)
    (T : Finset κ) (s : κ → Finset ι) (c : κ → ℂ) (y : κ → ι → ℂ → ℂ)
    (hcen : ∀ i ∈ T, (c i).re ∈ Icc 0 (2*π) ∧ (c i).im = 0)
    (hov : ∀ z, (T.filter fun i => z ∈ ball (c i) (8*w)).card ≤ D)
    (ha : ∀ i ∈ T, ∀ j ∈ s i, AnalyticOnNhd ℂ (y i j) (ball (c i) (8*w)))
    (hne : ∀ i ∈ T, ∀ j ∈ s i, ∀ z ∈ ball (c i) (8*w), y i j z ≠ 0)
    (hinj : ∀ i ∈ T, ∀ z ∈ ball (c i) (8*w), Set.InjOn (fun j => y i j z) (s i))
    (hz : ∀ i ∈ T, ∀ j ∈ s i, ∀ z ∈ ball (c i) (8*w),
      ((F.map (mapRingHom φ)).map (evalRingHom (Complex.exp (z * Complex.I)))).eval
        (y i j z) = 0) :
    w * (∑ i ∈ T, ∑ j ∈ s i, branchLogSup (c i) w (y i j)) ≤
      16 * D * (4 * (L * (8*w)) + 2 * (Module.finrank ℚ K * planeCoefficientHeight G)) := by
  obtain ⟨P, hp, hpL, hnorm, hc, hroot⟩ := exists_normalized_plane φ hg hL
  refine branch_sumlogs hp hpL hnorm.le hc hw hπ T s c y hcen hov ha hne hinj ?_
  intro i hi j hj z hzi
  apply (hroot _ _).mpr
  obtain ⟨Q, he⟩ := hdvd
  rw [he, Polynomial.map_mul, Polynomial.map_mul, eval_mul, hz i hi j hj z hzi, zero_mul]

/-- For w = 1/(L M), a total cost of C/w allows at most C L
branches exceeding M. The indices are counted separately in each disc. -/
theorem count_large_branches {M C : ℝ} (T : Finset κ) (s : κ → Finset ι)
    (A : κ → ι → ℝ) (ha : ∀ i ∈ T, ∀ j ∈ s i, 0 ≤ A i j)
    (hw : 0 ≤ w) (hm : (L : ℝ) * w * M = 1)
    (h : w * (∑ i ∈ T, ∑ j ∈ s i, A i j) ≤ C) :
    ((∑ i ∈ T, ((s i).filter fun j => M < A i j).card : ℕ) : ℝ) ≤ C * L := by
  have hrow (i : κ) (hi : i ∈ T) :
      M * (((s i).filter fun j => M < A i j).card : ℝ) ≤ ∑ j ∈ s i, A i j := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j hj _ => ha i hi j hj))
  have ht := Finset.sum_le_sum hrow
  rw [← Finset.mul_sum, ← Nat.cast_sum] at ht
  have hb := (mul_le_mul_of_nonneg_left ht hw).trans h
  have hc := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) L)
  rw [← mul_assoc, ← mul_assoc, hm, one_mul, mul_comm (L : ℝ) C] at hc
  exact hc

end Schinzel
