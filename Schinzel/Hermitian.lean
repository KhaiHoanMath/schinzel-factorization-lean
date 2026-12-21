module

public import Schinzel.Flip

@[expose] public section

/-!
# Conjugate reciprocals

For an involution of the coefficient field, conjugating the coefficients
and reversing exponents is itself an involution. Applying it to just one
factor preserves the product with the conjugate reciprocal.
-/

noncomputable section
namespace Schinzel.Hermitian
open AddMonoidAlgebra LaurentPolynomial
variable {K : Type*} [Field K] (σ : K ≃+* K)

def rev : LaurentPolynomial K →+* LaurentPolynomial K :=
  (mapRingHom ℤ σ.toRingHom).comp invert.toRingEquiv.toRingHom

@[simp] theorem rev_coeff (P : LaurentPolynomial K) (i : ℤ) :
    (rev σ P).coeff i = σ (P.coeff (-i)) := by
  change (mapRingHom ℤ σ.toRingHom (invert P)).coeff i = _
  rw [coeff_mapRingHom, invert_apply]
  rfl

theorem rev_rev (hσ : Function.Involutive σ) (P : LaurentPolynomial K) :
    rev σ (rev σ P) = P := by
  ext i
  rw [rev_coeff, rev_coeff, neg_neg, hσ _]

theorem flip_identity (hσ : Function.Involutive σ) (A B : LaurentPolynomial K) :
    (A * rev σ B) * rev σ (A * rev σ B) = (A * B) * rev σ (A * B) := by
  rw [map_mul, rev_rev σ hσ, map_mul]
  ac_rfl

end Schinzel.Hermitian
