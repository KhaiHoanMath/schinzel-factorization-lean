module

public import Schinzel.TracePolynomial

@[expose] public section

/-!
# Laurent polynomials invariant under inversion

The symmetric monomials satisfy the recurrence
`S₀ = 2`, `S₁ = X`, `Sₙ₊₂ = X Sₙ₊₁ - Sₙ` at `X = T + T⁻¹`.
Linearity therefore puts every sum `P + invert P` in the trace subring.
-/

noncomputable section
namespace Schinzel
open LaurentPolynomial

variable {K : Type*} [Field K]

private theorem traceMap_pair_nat (K : Type*) [Field K] (n : ℕ) :
    ∃ f : Polynomial K, traceMap K f = T n + T (-(n : ℤ)) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1 + 1, by simp⟩
  | one => exact ⟨Polynomial.X, by simp⟩
  | more n ih jh =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := jh
    refine ⟨Polynomial.X * g - f, ?_⟩
    rw [map_sub, map_mul, traceMap_X, hf, hg, sub_eq_iff_eq_add, add_mul, mul_add, mul_add,
      ← T_add, ← T_add, ← T_add, ← T_add,
      show 1 + ((n + 1 : ℕ) : ℤ) = ((n + 2 : ℕ) : ℤ) by omega,
      show 1 + -((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega,
      show -1 + ((n + 1 : ℕ) : ℤ) = (n : ℤ) by omega,
      show -1 + -((n + 1 : ℕ) : ℤ) = -((n + 2 : ℕ) : ℤ) by omega]
    ac_rfl

theorem traceMap_pair (K : Type*) [Field K] (i : ℤ) :
    ∃ f : Polynomial K, traceMap K f = T i + T (-i) := by
  obtain ⟨f, hf⟩ := traceMap_pair_nat K i.natAbs
  refine ⟨f, ?_⟩
  rw [hf, Int.natCast_natAbs]
  rcases le_total 0 i with hi | hi
  · rw [abs_of_nonneg hi]
  · rw [abs_of_nonpos hi, neg_neg, add_comm]

theorem exists_traceMap_sum_invert (P : LaurentPolynomial K) :
    ∃ f : Polynomial K, traceMap K f = P + invert P := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q ih jh =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := jh
    refine ⟨f + g, ?_⟩
    rw [map_add, hf, hg, map_add]
    ac_rfl
  | C_mul_T i c =>
    obtain ⟨f, hf⟩ := traceMap_pair K i
    refine ⟨Polynomial.C c * f, ?_⟩
    rw [map_mul, traceMap_C, hf, mul_add, map_mul, invert_C, invert_T]

/-- A Laurent polynomial fixed by inversion is a polynomial in `T + T⁻¹`. -/
theorem exists_traceMap [CharZero K] {P : LaurentPolynomial K} (h : invert P = P) :
    ∃ f : Polynomial K, traceMap K f = P := by
  obtain ⟨f, hf⟩ := exists_traceMap_sum_invert P
  refine ⟨Polynomial.C (2 : K)⁻¹ * f, ?_⟩
  rw [map_mul, traceMap_C, hf, h, ← two_mul,
    show (2 : LaurentPolynomial K) = C (2 : K) from (map_ofNat _ _).symm,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]

end Schinzel
