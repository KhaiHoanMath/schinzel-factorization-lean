module

public import Schinzel.CoverLaurent
public import Schinzel.CoverSpecialize
public import Schinzel.FactorCount
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The cyclic cover as an isogeny

With the coordinates ordered as (y,x), the cover sends (z,x) to
(x^a z^q,x). It contains the direction (B,1) precisely when B is
congruent to a modulo q. Hence all the covers needed for a stable line
are irreducible, without a restriction on their order.
-/

namespace Schinzel
open Polynomial Matrix
open scoped Matrix

variable {K : Type*} [Field K]

theorem bivariateLaurent_monomial (r s : ℕ) (c : K) :
    bivariateLaurent (C (C c * X^r) * X^s) =
      AddMonoidAlgebra.single ![(s : ℤ), (r : ℤ)] c := by
  apply (laurentTower (K := K) (n := 1)).injective
  simp only [bivariateLaurent, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, coe_mapRingHom]
  rw [RingEquiv.apply_symm_apply, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
    toLaurent_C_mul_X_pow, ← LaurentPolynomial.single_eq_C_mul_T]
  have hc : coverCoefficient (C c * X^r) =
      AddMonoidAlgebra.single (RankOne.coordinate.symm r) c := by
    apply RankOne.collapse.injective
    simp only [coverCoefficient, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    rw [RingEquiv.apply_symm_apply, toLaurent_C_mul_X_pow, ← LaurentPolynomial.single_eq_C_mul_T,
      RankOne.collapse, AddMonoidAlgebra.mapDomainRingEquiv_single, AddEquiv.apply_symm_apply]
  have he : unconsVec 1 ![(s : ℤ), (r : ℤ)] = ((s : ℤ), RankOne.coordinate.symm r) := by
    refine Prod.ext rfl ?_
    funext i
    fin_cases i
    rfl
  rw [hc, laurentTower, RingEquiv.trans_apply, AddMonoidAlgebra.mapDomainRingEquiv_single,
    he, AddMonoidAlgebra.curryRingEquiv_single]

/-- Evaluation on the line is the ordinary univariate substitution. -/
theorem spec_bivariateLaurent (B : ℕ) (F : Polynomial (K[X])) :
    spec ![(B : ℤ), 1] (bivariateLaurent F) = toLaurent (planeSpecialize B F) := by
  unfold planeSpecialize
  induction F using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, eval_add, map_add]
  | monomial s p =>
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, eval_add, map_add]
    | monomial r c =>
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, bivariateLaurent_monomial,
        spec_single, eval_mul, eval_C, eval_pow, eval_X, ← pow_mul, mul_assoc, ← pow_add,
        toLaurent_C_mul_X_pow, ← LaurentPolynomial.single_eq_C_mul_T]
      congr 1
      simp [dotProduct, Fin.sum_univ_two]
      ring

/-- Matrix for y = x^a z^q with x unchanged. -/
def cyclicMatrix (a q : ℕ) : Mat 2 := !![(q : ℤ), (a : ℤ); 0, 1]

theorem cyclicMatrix_det (a q : ℕ) : (cyclicMatrix a q).det = q := by
  simp [cyclicMatrix, Matrix.det_fin_two]

theorem cyclicMatrix_direction (a q b : ℕ) :
    (cyclicMatrix a q) *ᵥ ![(b : ℤ), 1] = ![((q*b+a : ℕ) : ℤ), 1] := by
  funext i
  fin_cases i <;> simp [cyclicMatrix, mulVec, dotProduct, Fin.sum_univ_two]

theorem bivariateLaurent_coverPoly (a q : ℕ) (F : Polynomial (K[X])) :
    bivariateLaurent (coverPoly a q F) = pull (cyclicMatrix a q) (bivariateLaurent F) := by
  unfold coverPoly
  induction F using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [add_comp, map_add, h₁, h₂, map_add, map_add]
  | monomial s p =>
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add, add_comp, map_add, h₁, h₂, map_add, map_add]
    | monomial r c =>
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp,
        X_comp, mul_pow, ← _root_.map_pow C, ← pow_mul, ← pow_mul, ← mul_assoc,
        ← _root_.map_mul C, mul_assoc, ← pow_add, bivariateLaurent_monomial,
        bivariateLaurent_monomial, pull_single]
      congr 1
      funext i
      fin_cases i <;> simp [cyclicMatrix, vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- Every cover carrying the stable line is irreducible on the torus. -/
theorem StableAlong.cyclic_cover_laurent {F : Polynomial (K[X])} {B a q t : ℕ}
    (hs : StableAlong (bivariateLaurent F) ![(B : ℤ), 1]) (hq : 0 < q) (hB : B = q*t+a) :
    Irreducible (bivariateLaurent (coverPoly a q F)) := by
  rw [bivariateLaurent_coverPoly]
  apply hs
  · rw [cyclicMatrix_det]
    exact Int.natCast_ne_zero.mpr hq.ne'
  refine ⟨![(t : ℤ), 1], ?_⟩
  change cyclicMatrix _ _ *ᵥ _ = _
  rw [cyclicMatrix_direction, ← hB]

/-- Stability along (B,1) supplies the irreducible generic cover for
every q, with a chosen to be the remainder of B modulo q. -/
theorem StableAlong.cyclic_cover {F : Polynomial (K[X])} {B : ℕ}
    (hs : StableAlong (bivariateLaurent F) ![(B : ℤ), 1]) (h0 : F.coeff 0 ≠ 0)
    (hd : 0 < F.natDegree) {q : ℕ} (hq : 0 < q) :
    Irreducible ((coverPoly (B % q) q F).map (algebraMap K[X] (FractionRing K[X]))) := by
  exact cyclic_cover_irreducible hq
    (hs.cyclic_cover_laurent hq (Nat.div_add_mod B q).symm) h0 hd

end Schinzel
