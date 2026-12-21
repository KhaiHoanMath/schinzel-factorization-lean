module

public import Schinzel.FiniteGauss
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

/-!
# Local discriminants after extending the field

The polynomial discriminant commutes with extension of fields. The
radius-one Gauss norm is likewise unchanged whenever the chosen absolute
value restricts to the original one. Thus no choice of a splitting field
changes the local quotient in the determinant comparison.
-/

namespace Schinzel
open Polynomial
variable {K L : Type*} [Field K] [Field L]

theorem discr_map_field (φ : K →+* L) (f : K[X]) : (f.map φ).discr = φ f.discr := by
  rcases f.natDegree.eq_zero_or_pos with h | h
  · rw [eq_C_of_natDegree_eq_zero h, map_C, discr_C, discr_C, map_one]
  have hm : 0 < (f.map φ).natDegree := by rwa [natDegree_map_eq_of_injective φ.injective]
  have h₁ := resultant_deriv (natDegree_pos_iff_degree_pos.mp hm)
  rw [derivative_map, natDegree_map_eq_of_injective φ.injective, resultant_map_map,
    leadingCoeff_map_of_injective φ.injective, resultant_deriv (natDegree_pos_iff_degree_pos.mp h),
    _root_.map_mul, _root_.map_mul, _root_.map_pow, map_neg, map_one] at h₁
  have hn : φ f.leadingCoeff ≠ 0 :=
    (map_ne_zero φ).mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt h))
  exact mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hn) h₁.symm

theorem gauss_map_field (φ : K →+* L) (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ)
    (he : ∀ x, w (φ x) = v x) (f : K[X]) :
    (f.map φ).gaussNorm w 1 = f.gaussNorm v 1 := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (f.map φ).exists_eq_gaussNorm w 1
    rw [hi, coeff_map, he]
    exact f.le_gaussNorm v zero_le_one i
  · obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm v 1
    rw [hi, ← he, ← coeff_map]
    exact (f.map φ).le_gaussNorm w zero_le_one i

theorem discr_ratio_map (φ : K →+* L) (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ)
    (he : ∀ x, w (φ x) = v x) (f : K[X]) :
    w (f.map φ).discr / (f.map φ).gaussNorm w 1 ^ (2 * ((f.map φ).natDegree - 1)) =
    v f.discr / f.gaussNorm v 1 ^ (2 * (f.natDegree - 1)) := by
  rw [discr_map_field, he, gauss_map_field φ v w he, natDegree_map_eq_of_injective φ.injective]

end Schinzel
