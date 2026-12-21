module

public import Schinzel.CoverSupport
public import Schinzel.WeightDeterminant
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The width of a resultant in a sloping strip

The coefficient of Z^i has x-exponents k for which qk - ai lies
in a fixed interval. In column j of the Sylvester matrix, the term
ai splits into the row weight and a shift depending on the column.
Every determinant term therefore has the same total shift.

Keeping the lower endpoint is important. A bound on the largest
exponent alone would retain an extra contribution from the slope a.
-/

namespace Schinzel
open Polynomial

variable {K : Type*} [Field K] {q a : ℕ} {u v r s : ℤ}
  {F G : Polynomial (K[X])}

private def columnShift (m n a : ℕ) (x y : ℤ) (j : Fin (m+n)) : ℤ :=
  j.addCases (fun k => y - (a : ℤ) * k.val) (fun k => x - (a : ℤ) * k.val)

private theorem shifted_coeff (hF : CoverBand q a u v F) (i j k : ℕ) :
    WeightBand q (u - (a : ℤ) * j + (a : ℤ) * i) (v - (a : ℤ) * j + (a : ℤ) * i)
      (if i ∈ Set.Icc j (j + k) then F.coeff (i - j) else 0) := by
  split
  · rename_i hi
    have h := hF (i - j)
    rw [Nat.cast_sub hi.1, mul_sub] at h
    exact h.mono (by omega) (by omega)
  · exact WeightBand.zero

/-- The weighted width of the resultant has the usual bidegree bound
with the widths of the two strips in place of the x-degrees. -/
theorem resultant_width (hF : CoverBand q a u v F) (hG : CoverBand q a r s G)
    (m n : ℕ) :
    ∃ l t : ℤ, WeightBand q l t (F.resultant G m n) ∧
      t - l = (m : ℤ) * (s - r) + (n : ℤ) * (v - u) := by
  let w := fun i : Fin (m+n) => (a : ℤ) * i.val
  have hh (i j : Fin (m+n)) :
      WeightBand q (columnShift m n a u r j + w i) (columnShift m n a v s j + w i)
        (sylvester F G m n i j) := by
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, columnShift, Fin.addCases_left]
      exact shifted_coeff hG _ _ _
    | right j =>
      simp only [sylvester, Matrix.of_apply, columnShift, Fin.addCases_right]
      exact shifted_coeff hF _ _ _
  refine ⟨_, _, det_weightBand q _ _ w _ hh, ?_⟩
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Fin.sum_univ_add]
  simp [columnShift, mul_sub]

end Schinzel
