module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-!
# Substitution on a cyclic cover

We use polynomials in the second coordinate with coefficients in K[x].
The cover sends y to x^a z^q. An index j in y therefore contributes
only to the coefficient of z^(qj), and its coefficient gains a factor x^(aj).
-/

namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {q : ℕ}

/-- Substitution in the second variable on the cover of order q. -/
noncomputable def coverPoly (a q : ℕ) (P : Polynomial (K[X])) : Polynomial (K[X]) :=
  P.comp (C ((X : K[X])^a) * X^q)

theorem coverPoly_natDegree (a q : ℕ) (P : Polynomial (K[X])) :
    (coverPoly a q P).natDegree = q * P.natDegree := by
  rw [coverPoly, natDegree_comp, natDegree_C_mul_X_pow _ _ (pow_ne_zero _ X_ne_zero), mul_comm]

theorem coverPoly_coeff (a : ℕ) (hq : 0 < q) (P : Polynomial (K[X])) (i : ℕ) :
    (coverPoly a q P).coeff i =
      if q ∣ i then P.coeff (i / q) * X ^ (a * (i / q)) else 0 := by
  rw [coverPoly, comp_eq_sum_left, coeff_sum]
  simp only [mul_pow, ← map_pow, ← pow_mul, ← mul_assoc, ← map_mul, Polynomial.sum]
  simp only [C_mul_X_pow_eq_monomial, coeff_monomial, Finsupp.single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (i / q), Nat.mul_div_cancel' h, ite_eq_left rfl]
    · intro j _ hj
      apply ite_eq_right
      intro he
      exact hj (by rw [← he, Nat.mul_div_cancel_left j hq])
    · intro hi
      rw [notMem_support_iff.mp hi, zero_mul]
      split <;> rfl
  · apply Finset.sum_eq_zero
    intro j _
    apply ite_eq_right
    exact fun he => h ⟨j, he.symm⟩

theorem coverPoly_coeff_mul (a : ℕ) (hq : 0 < q) (P : Polynomial (K[X])) (i : ℕ) :
    (coverPoly a q P).coeff (q * i) = P.coeff i * X ^ (a * i) := by
  rw [coverPoly_coeff a hq, ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left i hq]

theorem coverPoly_ne_zero (a : ℕ) (hq : 0 < q) {P : Polynomial (K[X])} (hp : P ≠ 0) :
    coverPoly a q P ≠ 0 := by
  intro he
  have h := coverPoly_coeff_mul a hq P P.natDegree
  rw [he, coeff_zero] at h
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ X_ne_zero)) h.symm

/-- A row on the cyclic cover, with P denoting a truncation. -/
noncomputable def coverRow (a q l b : ℕ) (P : Polynomial (K[X])) : Polynomial (K[X]) :=
  C ((X : K[X])^l) * X^b * coverPoly a q P

theorem coverRow_ne_zero (a : ℕ) (hq : 0 < q) (l b : ℕ) {P : Polynomial (K[X])} (hp : P ≠ 0) :
    coverRow a q l b P ≠ 0 :=
  mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))
    (pow_ne_zero _ X_ne_zero)) (coverPoly_ne_zero a hq hp)

theorem coverRow_natDegree (a : ℕ) (hq : 0 < q) (l b : ℕ) {P : Polynomial (K[X])} (hp : P ≠ 0) :
    (coverRow a q l b P).natDegree = q * P.natDegree + b := by
  rw [coverRow, natDegree_mul (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))
    (pow_ne_zero _ X_ne_zero)) (coverPoly_ne_zero a hq hp),
    natDegree_C_mul_X_pow _ _ (pow_ne_zero _ X_ne_zero), coverPoly_natDegree, add_comm]

theorem coverPoly_eval (a q : ℕ) (P : Polynomial (K[X])) (z : K[X]) :
    (coverPoly a q P).eval z = P.eval (X ^ a * z ^ q) := by
  rw [coverPoly, eval_comp, eval_mul, eval_C, eval_pow, eval_X]

theorem coverRow_eval (a q l b : ℕ) (P : Polynomial (K[X])) (z : K[X]) :
    (coverRow a q l b P).eval z = X ^ l * z ^ b * P.eval (X ^ a * z ^ q) := by
  rw [coverRow, eval_mul, eval_mul, eval_C, eval_pow, eval_X, coverPoly_eval]

end Schinzel
