module

public import Mathlib.Algebra.Algebra.Defs
public import Schinzel.CoverPolynomial

@[expose] public section

/-!
# The power line and its lifts to cyclic covers

A point of the power line lifts by the quotient in the division of B by q.
Before lifting, if the x-degree is less than B, each y-coefficient
occupies its own disjoint interval in the specialization.
-/

namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {B t a q L : ℕ} {P : Polynomial (K[X])}

/-- The specialization P(x, x^B). -/
noncomputable def planeSpecialize (B : ℕ) (P : Polynomial (K[X])) : K[X] :=
  P.eval ((X : K[X]) ^ B)

theorem planeSpecialize_coverPoly (hB : B = q * t + a) (P : Polynomial (K[X])) :
    planeSpecialize t (coverPoly a q P) = planeSpecialize B P := by
  rw [planeSpecialize, coverPoly_eval, planeSpecialize, ← pow_mul, ← pow_add,
    Nat.mul_comm t q, Nat.add_comm a _, hB]

theorem planeSpecialize_coverRow (hB : B = q * t + a) (l b : ℕ) (P : Polynomial (K[X])) :
    planeSpecialize t (coverRow a q l b P) = X ^ (l + b * t) * planeSpecialize B P := by
  rw [planeSpecialize, coverRow, eval_mul, eval_mul, eval_C, eval_pow, eval_X, ← pow_mul,
    ← pow_add, Nat.mul_comm t b]
  exact congrArg (X ^ (l + b * t) * ·) (planeSpecialize_coverPoly hB P)

theorem planeSpecialize_eval₂ {E : Type*} [Field E] [Algebra K E]
    (B : ℕ) (P : Polynomial (K[X])) (x : E) :
    (planeSpecialize B P).eval₂ (algebraMap K E) x =
      P.eval₂ (eval₂RingHom (algebraMap K E) x) (x ^ B) := by
  have h := eval₂_at_apply (p := P) (eval₂RingHom (algebraMap K E) x) (X ^ B)
  rw [map_pow, coe_eval₂RingHom, eval₂_X] at h
  exact h.symm

/-- The interval starting at Bj contains exactly the coefficients of
the j-th slice, padded by zeros. -/
theorem planeSpecialize_coeff (hB : L < B) (hP : ∀ j, (P.coeff j).natDegree ≤ L)
    (j r : ℕ) (hr : r < B) :
    (planeSpecialize B P).coeff (r + B*j) = (P.coeff j).coeff r := by
  rw [planeSpecialize, eval_eq_sum, coeff_sum, Polynomial.sum, Finset.sum_eq_single j]
  · rw [← pow_mul, coeff_mul_X_pow]
  · intro i _ hij
    rw [← pow_mul, coeff_mul_X_pow']
    rcases lt_or_gt_of_ne hij with h | h
    · have hle := Nat.mul_le_mul_left B h
      rw [Nat.mul_succ] at hle
      rw [ite_eq_left (by omega)]
      exact coeff_eq_zero_of_natDegree_lt ((hP i).trans_lt (by omega))
    · have hle := Nat.mul_le_mul_left B h
      rw [Nat.mul_succ] at hle
      exact ite_eq_right (by omega)
  · intro hj
    rw [notMem_support_iff.mp hj, zero_mul, coeff_zero]

theorem planeSpecialize_ne_zero (hB : L < B) (hP : ∀ j, (P.coeff j).natDegree ≤ L)
    (hp : P ≠ 0) : planeSpecialize B P ≠ 0 := by
  intro he
  have h := planeSpecialize_coeff hB hP P.natDegree P.leadingCoeff.natDegree
    ((hP P.natDegree).trans_lt hB)
  rw [he, coeff_zero] at h
  exact (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)) h.symm

end Schinzel
