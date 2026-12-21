module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

@[expose] public section

/-!
# Uniform bounds for the scaled coefficients of a sparse polynomial

A single nonzero multiplier clears the denominators. The scaled
coefficients have bounded sum of absolute values at every complex
embedding, and each has absolute value at most one for any
nonarchimedean absolute value.
-/

namespace Schinzel
open NumberField Polynomial
open scoped nonZeroDivisors

/-- Clear all denominators at once, then take an upper bound over
the finitely many complex embeddings. -/
theorem gap_coefficients {ι K : Type*} [Field K] [NumberField K]
    (s : Finset ι) (c : ι → K) :
    ∃ (m : K) (B : ℝ), m ≠ 0 ∧ 1 ≤ B ∧ (∀ i ∈ s, IsIntegral ℤ (m * c i)) ∧
      ∀ σ : K →+* ℂ, ∑ i ∈ s, ‖σ (m * c i)‖ ≤ B := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ s c
  let m := algebraMap (𝓞 K) K d.val
  let b (σ : K →+* ℂ) := ∑ i ∈ s, ‖σ (m * c i)‖
  obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨m, max 1 B, RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero d.property),
    le_max_left _ _, ?_, fun σ => (hB ⟨σ, rfl⟩).trans (le_max_right _ _)⟩
  intro i hi
  obtain ⟨y, hy⟩ := hd i hi
  unfold m
  rw [← Algebra.smul_def, ← hy]
  exact y.2

/-- In a monic integral equation the leading term would strictly
dominate every other term if the root had absolute value above one. -/
theorem nonarchimedean_le_one_of_integral {E : Type*} [Field E] [NumberField E]
    {x : E} (hi : IsIntegral ℤ x) (v : AbsoluteValue E ℝ) (hv : IsNonarchimedean v) :
    v x ≤ 1 := by
  by_contra! hx
  obtain ⟨f, hm, hf⟩ := hi
  rw [eval₂_eq_sum_range] at hf
  let g (i : ℕ) := algebraMap ℤ E (f.coeff i) * x ^ i
  have htop : v (g f.natDegree) = v x ^ f.natDegree := by
    unfold g
    rw [hm.coeff_natDegree, map_one, one_mul, map_pow]
  have hlt (j : ℕ) (hj : j ∈ Finset.range (f.natDegree + 1)) (hne : j ≠ f.natDegree) :
      v (g j) < v (g f.natDegree) := by
    rw [htop]
    unfold g
    rw [map_mul, eq_intCast, map_pow]
    have hcoeff : v (f.coeff j : E) ≤ 1 :=
      hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) v.map_neg
    rw [Finset.mem_range] at hj
    exact (mul_le_of_le_one_left (pow_nonneg (v.nonneg _) _) hcoeff).trans_lt
      (pow_lt_pow_right₀ hx (by omega))
  have he := hv.apply_sum_eq_of_lt g v.map_neg (Finset.self_mem_range_succ f.natDegree) hlt
  change (∑ i ∈ Finset.range (f.natDegree + 1), g i) = 0 at hf
  rw [hf, map_zero, htop] at he
  exact (pow_pos (zero_lt_one.trans hx) _).ne he

end Schinzel
