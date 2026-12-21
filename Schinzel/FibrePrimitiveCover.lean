module

public import Schinzel.FibreConverse

@[expose] public section

/-!
# Cyclic covers over the generic point of the x-line

The only common factor the substitution can introduce into a primitive
equation is a power of x. The argument below bounds the power directly,
without comparing individual irreducible factors of the coefficients.
-/

namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {a q : ℕ} {F : Polynomial (K[X])}

theorem cover_content_dvd [NormalizedGCDMonoid K[X]] (a : ℕ) (hq : 0 < q)
    (hp : F.IsPrimitive) : (coverPoly a q F).content ∣ X ^ (a * F.natDegree) := by
  have he := associated_content_C_mul (X ^ (a * F.natDegree)) F
  rw [hp.content_eq_one, mul_one] at he
  refine dvd_trans (dvd_content_iff_C_dvd.mpr ?_) he.dvd
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [coeff_C_mul, mul_comm]
  by_cases h : i ≤ F.natDegree
  · have h1 := content_dvd_coeff (p := coverPoly a q F) (q*i)
    rw [coverPoly_coeff_mul a hq] at h1
    exact h1.trans (mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.mul_le_mul_left a h)))
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h), zero_mul]
    exact dvd_zero _

theorem cover_irreducible_of_fraction (hq : 0 < q) (hp : F.IsPrimitive)
    (h0 : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree)
    (hi : Irreducible ((coverPoly a q F).map (algebraMap K[X] (FractionRing K[X])))) :
    Irreducible (bivariateLaurent (coverPoly a q F)) := by
  let _ : NormalizedGCDMonoid K[X] := Classical.choice inferInstance
  let P := coverPoly a q F
  have hP : 0 < P.natDegree := by
    unfold P; rw [coverPoly_natDegree]
    exact Nat.mul_pos hq hd
  have hP0 : P.coeff 0 ≠ 0 := by simpa [P,coverPoly_coeff a hq] using h0
  have hc : IsUnit (bivariateLaurent (C P.content)) := by
    refine isUnit_of_dvd_unit (_root_.map_dvd (bivariateLaurent.comp C)
      (cover_content_dvd a hq hp)) ?_
    have hu : IsUnit (bivariateLaurent (C (C (1:K) * X ^ (a * F.natDegree)) * X ^ 0)) := by
      rw [bivariateLaurent_monomial]
      exact monomial_unit _ one_ne_zero
    simpa using hu
  have hu : IsUnit (C (algebraMap K[X] (FractionRing K[X]) P.content)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (content_eq_zero_iff.not.mpr (ne_zero_of_natDegree_gt hP))))
  change Irreducible (P.map _) at hi
  rw [P.eq_C_content_mul_primPart, Polynomial.map_mul, map_C, irreducible_isUnit_mul hu] at hi
  change Irreducible (bivariateLaurent P)
  rw [P.eq_C_content_mul_primPart, map_mul, irreducible_isUnit_mul hc]
  refine irreducible_bivariateLaurent
    (P.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map.mpr hi) ?_ ?_
  · exact fun h => hP0 (X_dvd_iff.mp ((X_dvd_iff.mpr h).trans P.primPart_dvd))
  · rwa [natDegree_primPart]

theorem cover_primPart_irreducible [NormalizedGCDMonoid K[X]]
    (hF : F ≠ 0)
    (hi : Irreducible ((coverPoly a q F).map (algebraMap K[X] (FractionRing K[X])))) :
    Irreducible ((coverPoly a q F.primPart).map (algebraMap K[X] (FractionRing K[X]))) := by
  have hu : IsUnit (C (algebraMap K[X] (FractionRing K[X]) F.content)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (content_eq_zero_iff.not.mpr hF)))
  rw [F.eq_C_content_mul_primPart, coverPoly, mul_comp, C_comp,
    Polynomial.map_mul, map_C, irreducible_isUnit_mul hu] at hi
  exact hi

end Schinzel
