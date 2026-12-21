module

public import Schinzel.RankOneLaurent
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

@[expose] public section

/-!
# Inversion of rational Laurent relations

If the absolute minimal polynomial of z is reciprocal, then z and its
inverse satisfy the same rational polynomial relations. Applying this to
a power of z gives an inversion test for divisors of rational Laurent
polynomials over an arbitrary number field.
-/

noncomputable section

namespace Schinzel
open Polynomial

/-- A reciprocal integral minimal polynomial makes every rational
polynomial relation at z hold at the inverse of z. -/
theorem aeval_inv_of_reciprocal {E : Type*} [Field E] [CharZero E] {z : E}
    (h0 : z ≠ 0) (hi : IsIntegral ℤ z)
    (hr : Associated (minpoly ℤ z) (minpoly ℤ z).reverse)
    {q : ℚ[X]} (hq : aeval z q = 0) : aeval z⁻¹ q = 0 := by
  let _ := invertibleOfNonzero h0
  have he : aeval z⁻¹ (minpoly ℤ z).reverse = 0 := by
    rw [aeval_def, ← invOf_eq_inv, eval₂_reverse_eq_zero_iff, ← aeval_def, minpoly.aeval]
  rw [aeval_def]
  apply eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (minpoly.dvd ℚ z hq)
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, ← aeval_def, aeval_map_algebraMap,
    aeval_def]
  exact eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hr.symm.dvd he

variable {K : Type*} [Field K] [NumberField K] {f : K[X]} [hf : Fact (Irreducible f)]
  {p : ℕ} {z : AdjoinRoot f}

/-- The inverse of z^p is an absolute conjugate of z^p. -/
theorem dvd_reverse_of_reciprocal
    (hz : z ^ p = AdjoinRoot.root f) (h0 : z ≠ 0) (hi : IsIntegral ℤ z)
    (hr : Associated (minpoly ℤ z) (minpoly ℤ z).reverse)
    {q : ℚ[X]} (hd : f ∣ q.map (algebraMap ℚ K)) :
    f ∣ (q.map (algebraMap ℚ K)).reverse := by
  let _ := charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot f)).injective
  have hq : aeval z (q.comp (X ^ p)) = 0 := by
    rw [aeval_comp, aeval_X_pow, hz, ← aeval_map_algebraMap K,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hd
  have hy := aeval_inv_of_reciprocal h0 hi hr hq
  rw [aeval_comp, aeval_X_pow, inv_pow, hz, ← aeval_map_algebraMap K, aeval_def] at hy
  have hn : AdjoinRoot.root f ≠ 0 := hz ▸ pow_ne_zero p h0
  let _ := invertibleOfNonzero (inv_ne_zero hn)
  have h := (eval₂_reverse_eq_zero_iff _ _ _).mpr hy
  rwa [invOf_eq_inv, inv_inv, ← aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h

private theorem map_toLaurent_rat (q : ℚ[X]) :
    AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℚ K) q.toLaurent =
      (q.map (algebraMap ℚ K)).toLaurent := by
  induction q using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial k c =>
    rw [map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      toLaurent_C_mul_X_pow, toLaurent_C_mul_X_pow, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single]

/-- If a rational Laurent polynomial vanishes at z^p, the same factor
divides the polynomial obtained by inverting the variable. -/
theorem dvd_power_neg_one_of_reciprocal {Q : LaurentPolynomial ℚ}
    (hz : z ^ p = AdjoinRoot.root f) (h0 : z ≠ 0) (hi : IsIntegral ℤ z)
    (hr : Associated (minpoly ℤ z) (minpoly ℤ z).reverse)
    (hd : f.toLaurent ∣ AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℚ K) Q) :
    f.toLaurent ∣ RankOne.power (-1) (AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℚ K) Q) := by
  obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow Q
  have ha : Associated Q q.toLaurent := by
    rw [hq]
    exact associated_mul_unit_right _ _ (LaurentPolynomial.isUnit_T _)
  have hb := ha.map (AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℚ K))
  rw [map_toLaurent_rat] at hb
  have hc : f.coeff 0 ≠ 0 := by
    intro h
    have hx := AdjoinRoot.mk_eq_zero.mpr (irreducible_X.dvd_symm hf.out (X_dvd_iff.mpr h))
    rw [AdjoinRoot.mk_X, ← hz] at hx
    exact pow_ne_zero _ h0 hx
  have he := (RankOne.toLaurent_dvd_iff hc).mp (hb.dvd_iff_dvd_right.mp hd)
  have hs := RankOne.power_associated_signed (-1) (q.map (algebraMap ℚ K))
  rw [RankOne.signedExpand, ite_eq_left (by decide : (-1 : ℤ) < 0),
    show (-1 : ℤ).natAbs = 1 by rfl, expand_one] at hs
  exact (((hb.map (RankOne.power (-1))).trans hs).dvd_iff_dvd_right).mpr
    (_root_.map_dvd toLaurent (dvd_reverse_of_reciprocal hz h0 hi hr he))

end Schinzel
