module

public import Schinzel.Torsion
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-!
# Clearing Laurent denominators

For a domain `R`, a Laurent polynomial with coefficients in `Frac(R)` admits
one common denominator in `R`. The coefficient map is injective and the
nonzero constant polynomials over `R` become units. The resulting localization
is a principal ideal domain.
-/

noncomputable section
namespace Schinzel.Elimination

open AddMonoidAlgebra LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- Extend coefficients to the fraction field, leaving exponents unchanged. -/
def liftCoeffs : LaurentPolynomial R →+* LaurentPolynomial (FractionRing R) :=
  AddMonoidAlgebra.mapRingHom ℤ (algebraMap R (FractionRing R))

theorem liftCoeffs_injective : Function.Injective (liftCoeffs (R := R)) :=
  AddMonoidAlgebra.map_injective (algebraMap R (FractionRing R)).toAddMonoidHom
    (IsFractionRing.injective R (FractionRing R))

@[simp] theorem liftCoeffs_C (c : R) :
    liftCoeffs (C c) = C (algebraMap R (FractionRing R) c) :=
  AddMonoidAlgebra.mapRingHom_single _ 0 _

variable [IsDomain R]

theorem liftCoeffs_unit {c : R} (hc : c ≠ 0) : IsUnit (liftCoeffs (C c)) := by
  rw [liftCoeffs_C]
  exact (isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_eq_zero_iff.not.mpr hc)).map _

/-- Each monomial needs only a single denominator. When adding two
Laurent polynomials, use the product of their denominators. -/
theorem clearCoeffs (P : LaurentPolynomial (FractionRing R)) :
    ∃ c : R, c ≠ 0 ∧ ∃ F : LaurentPolynomial R, P * liftCoeffs (C c) = liftCoeffs F := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨c, hc, F, he⟩ := hP
    obtain ⟨d, hd, G, hf⟩ := hQ
    refine ⟨c * d, mul_ne_zero hc hd, F * C d + G * C c, ?_⟩
    rw [map_mul, map_mul, add_mul, ← mul_assoc, he, mul_comm (liftCoeffs (C c)),
      ← mul_assoc, hf, map_add, map_mul, map_mul]
  | single i r =>
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective R r
    have hy' := mem_nonZeroDivisors_iff_ne_zero.mp hy
    refine ⟨y, hy', single i x, ?_⟩
    rw [liftCoeffs_C]
    change single _ _ * single 0 _ = _
    rw [single_mul_single, add_zero, div_mul_cancel₀ _
      (IsFractionRing.to_map_eq_zero_iff.not.mpr hy')]
    exact (AddMonoidAlgebra.mapRingHom_single _ _ _).symm

open scoped AlgebraMonoidAlgebra

/-- The Laurent ring over the fraction field is exactly the localization
of the Laurent ring at its nonzero coefficients. -/
theorem localization :
    IsLocalization ((nonZeroDivisors R).map (C : R →+* LaurentPolynomial R))
      (LaurentPolynomial (FractionRing R)) where
  map_units y := by
    obtain ⟨c, hc, he⟩ := y.property
    change IsUnit (liftCoeffs y.val)
    rw [← he]
    exact liftCoeffs_unit (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  surj P := by
    obtain ⟨c, hc, F, h⟩ := clearCoeffs P
    exact ⟨⟨F, ⟨C c, c, mem_nonZeroDivisors_iff_ne_zero.mpr hc, rfl⟩⟩, h⟩
  exists_of_eq h := ⟨1, congrArg (fun z ↦ 1 * z) (liftCoeffs_injective h)⟩

/-- Every model of the localization at nonzero coefficients is a principal
ideal ring, by transport from the Laurent ring over the fraction field. -/
theorem localization_pid (R : Type*) [CommRing R] [IsDomain R]
    (S : Type*) [CommRing S] [Algebra (LaurentPolynomial R) S]
    [IsLocalization ((nonZeroDivisors R).map (C : R →+* LaurentPolynomial R)) S] :
    IsPrincipalIdealRing S := by
  let _ := localization (R := R)
  let _ := laurent_pid (FractionRing R)
  let e := IsLocalization.algEquiv
    ((nonZeroDivisors R).map (C : R →+* LaurentPolynomial R))
    (LaurentPolynomial (FractionRing R)) S
  exact IsPrincipalIdealRing.of_surjective e e.surjective

end Schinzel.Elimination
