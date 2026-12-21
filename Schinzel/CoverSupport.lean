module

public import Schinzel.CoverPolynomial
public import Schinzel.WeightBand
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted degree bounds on the cyclic cover

The support strip has weight q on the exponent of x and weight -a
on that of z. The substitution preserves q times the original x
exponent. Translating the strip by a row monomial adds exactly ql - ab.
-/

namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {q b L h l : ℕ}

/-- The weight qk - ai of each exponent pair (k,i) is in [l,h]. -/
def CoverBand (q a : ℕ) (l h : ℤ) (P : Polynomial (K[X])) : Prop :=
  ∀ i : ℕ, WeightBand q (l + (a : ℤ)*i) (h + (a : ℤ)*i) (P.coeff i)

theorem coverPoly_band (a : ℕ) (hq : 0 < q) {P : Polynomial (K[X])}
    (hP : ∀ i, (P.coeff i).natDegree ≤ L) :
    CoverBand q a 0 (↑(q*L : ℕ)) (coverPoly a q P) := by
  intro i
  rw [coverPoly_coeff a hq]
  split
  · rename_i hi
    have hh : WeightBand q 0 (↑(q*L : ℕ)) (P.coeff (i / q)) := by
      intro k hk
      have hle := Nat.mul_le_mul_left q ((le_natDegree_of_mem_supp k hk).trans (hP _))
      exact ⟨Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _), by exact_mod_cast hle⟩
    have he : (q : ℤ) * (↑(a * (i / q) : ℕ)) = (a : ℤ) * i := by
      have h : q * (a * (i / q)) = a * i := by
        rw [mul_left_comm, Nat.mul_div_cancel' hi]
      exact_mod_cast h
    rw [← he]
    exact hh.mul (WeightBand.X_pow _ _)
  · exact WeightBand.zero

theorem coverRow_band (a : ℕ) (hb : b < q) (hl : l < h) {P : Polynomial (K[X])}
    (hP : ∀ i, (P.coeff i).natDegree ≤ L) :
    CoverBand q a (-↑(a*(q-1) : ℕ)) (↑(q*(h-1+L) : ℕ)) (coverRow a q l b P) := by
  intro i
  rw [coverRow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split
  · rename_i hi
    have hq := Nat.zero_lt_of_lt hb
    have hs := (WeightBand.X_pow (K := K) q l).mul (coverPoly_band a hq hP (i - b))
    rw [Nat.cast_sub hi] at hs
    have h₁ : (a : ℤ) * b ≤ (↑(a*(q-1) : ℕ)) := by
      exact_mod_cast Nat.mul_le_mul_left a (show b ≤ q-1 by omega)
    have h₂ : (q : ℤ) * l + (↑(q*L : ℕ)) ≤ (↑(q*(h-1+L) : ℕ)) := by
      rw [Nat.mul_add]
      exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left q (show l ≤ h-1 by omega)) (q*L)
    have h₃ : (0 : ℤ) ≤ (q : ℤ) * l :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have h₄ : (0 : ℤ) ≤ (a : ℤ) * b :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    apply hs.mono <;> rw [mul_sub] <;> omega
  · rw [mul_zero]
    exact WeightBand.zero

end Schinzel
