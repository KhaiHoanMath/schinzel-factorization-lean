module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

/-! # Homogeneity of the discriminant in positive degree -/

namespace Schinzel

open Polynomial

/-- Scaling an equation of degree d multiplies its discriminant by the
scalar to the power 2(d − 1). Using the nominal derivative degree d − 1
allows the argument to work in arbitrary characteristic. -/
theorem discr_C_mul {K : Type*} [Field K] (f : K[X]) (hf : 0 < f.natDegree)
    (c : K) (hc : c ≠ 0) :
    (C c * f).discr = c ^ (2 * (f.natDegree - 1)) * f.discr := by
  have hd : 0 < (C c * f).natDegree := by rwa [natDegree_C_mul hc]
  have he := resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)
  rw [natDegree_C_mul hc, derivative_C_mul, resultant_C_mul_left, resultant_C_mul_right,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hf), leadingCoeff_mul, leadingCoeff_C,
    ← mul_assoc (c ^ _), ← pow_add,
    show f.natDegree - 1 + f.natDegree = 2 * (f.natDegree - 1) + 1 by omega, pow_succ] at he
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hf)
  apply mul_left_cancel₀ (mul_ne_zero
    (pow_ne_zero (f.natDegree * (f.natDegree - 1) / 2) (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)))
    (mul_ne_zero hc hl))
  rw [← he]
  ac_rfl

end Schinzel
