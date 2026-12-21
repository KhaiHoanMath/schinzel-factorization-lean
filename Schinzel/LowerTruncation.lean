module

public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-!
# Reversing a lower truncation

The first k coefficients of P occur in reverse order and with opposite
sign in degrees 1 through k. The constant coefficient is zero.
-/

namespace Schinzel

open Polynomial

variable {K : Type*} [Field K]

/-- The negative of the lower truncation, reversed about degree k. -/
noncomputable def lowerCut (P : K[X]) : ℕ → K[X]
  | 0 => 0
  | k + 1 => (lowerCut P k - C (P.coeff k)) * X

@[simp] theorem lowerCut_zero (P : K[X]) : lowerCut P 0 = 0 := rfl

theorem lowerCut_succ (P : K[X]) (k : ℕ) :
    lowerCut P (k + 1) = (lowerCut P k - C (P.coeff k)) * X := rfl

theorem lowerCut_coeff (P : K[X]) (k i : ℕ) :
    (lowerCut P k).coeff i = if 0 < i ∧ i ≤ k then -P.coeff (k - i) else 0 := by
  induction k generalizing i with
  | zero => cases i <;> simp
  | succ k ih =>
    rw [lowerCut_succ]
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_mul_X, coeff_sub, ih, coeff_C]
      cases i <;> simp [Nat.succ_sub_succ_eq_sub]

end Schinzel
