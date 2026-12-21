module

public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# Evaluation of successive truncations

Polynomials of successive degrees give a triangular change of basis
from monomials. Its diagonal consists of their leading coefficients.
-/

namespace Schinzel
open Polynomial Matrix

/-- Evaluation at distinct nodes has nonzero determinant, without any
normalization of the leading coefficients. -/
theorem truncation_det_ne_zero {K : Type*} [Field K] {d : ℕ}
    (z : Fin d → K) (hz : Function.Injective z) (p : Fin d → K[X])
    (hp : ∀ i, (p i).natDegree = i.val) (hne : ∀ i, p i ≠ 0) :
    (Matrix.of (fun i j => (p i).eval (z j))).det ≠ 0 := by
  have hdeg : ∀ i, (p i).natDegree ≤ i.val := fun i => (hp i).le
  rw [← det_transpose]
  change (Matrix.of (fun i j => (p j).eval (z i))).det ≠ 0
  rw [eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials z p hdeg, det_mul]
  refine mul_ne_zero (det_vandermonde_ne_zero_iff.mpr hz)
    ((matrixOfPolynomials_isUpperTriangular p hdeg).det_ne_zero_iff.mpr ?_)
  intro i
  change (p i).coeff i.val ≠ 0
  rw [← hp i, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (hne i)

end Schinzel
