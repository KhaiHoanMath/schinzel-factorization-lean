module

public import Schinzel.CoverPolynomial
public import Schinzel.Extend
public import Schinzel.OneVariable
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

/-!
# From the Laurent cover to the generic fibre

A nonconstant polynomial in the cover variable with nonzero constant
term remains a nonunit after adjoining the inverses of both variables.
Consequently Laurent irreducibility forces the primitive part to be
irreducible. Gauss's lemma gives irreducibility over the function field.
-/

noncomputable section
namespace Schinzel
open Polynomial

variable {K : Type*} [Field K]

/-- Embed the coefficient ring by adjoining the inverse of its variable. -/
def coverCoefficient : K[X] →+* Laurent K 1 :=
  RankOne.collapse.symm.toRingHom.comp toLaurent

theorem coverCoefficient_injective :
    Function.Injective (coverCoefficient (K := K)) :=
  RankOne.collapse.symm.injective.comp toLaurent_injective

/-- The outer variable is the first Laurent coordinate. The inner
variable is the second. -/
def bivariateLaurent : Polynomial (K[X]) →+* Laurent K 2 :=
  laurentTower.symm.toRingHom.comp (toLaurent.comp (mapRingHom coverCoefficient))

private theorem unit_of_unit_toLaurent {R : Type*} [CommRing R] [IsDomain R]
    {g : R[X]} (h0 : g.coeff 0 ≠ 0) (hu : IsUnit (toLaurent g)) : IsUnit g := by
  let φ := IsLocalization.toLocalizationMap (.powers (X : R[X])) (LaurentPolynomial R)
  have hd : toLaurent g ∣ toLaurent 1 := hu.dvd
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (φ.map_dvd_map (m₁ := g) (m₂ := 1)).mp hd
  rw [mul_one] at hn
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow prime_X n).mp hn
  cases i with
  | zero => rw [pow_zero] at hi; exact associated_one_iff_isUnit.mp hi
  | succ i =>
    exact (h0 (X_dvd_iff.mp ((dvd_pow_self _ (Nat.succ_ne_zero i)).trans hi.symm.dvd))).elim

variable {F : Polynomial (K[X])}

/-- A Laurent unit with nonzero constant term in the outer variable
has degree zero in that variable. -/
theorem bivariateLaurent_unit_degree (h0 : F.coeff 0 ≠ 0)
    (hu : IsUnit (bivariateLaurent F)) : F.natDegree = 0 := by
  have hu' := hu.map laurentTower
  change IsUnit (laurentTower (laurentTower.symm ((F.map coverCoefficient).toLaurent))) at hu'
  rw [RingEquiv.apply_symm_apply] at hu'
  have hc : (F.map coverCoefficient).coeff 0 ≠ 0 := by
    rw [coeff_map]
    exact (map_ne_zero_iff _ coverCoefficient_injective).mpr h0
  have hn := natDegree_eq_zero_of_isUnit (unit_of_unit_toLaurent hc hu')
  rwa [natDegree_map_eq_of_injective coverCoefficient_injective] at hn

private theorem primitive_irreducible_of_laurent (hi : Irreducible (bivariateLaurent F))
    (h0 : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree) (hp : F.IsPrimitive) :
    Irreducible F := by
  have unit (g : Polynomial (K[X])) (hg : g ∣ F) (hu : IsUnit (bivariateLaurent g)) :
      IsUnit g := by
    have hg0 : g.coeff 0 ≠ 0 :=
      fun h => h0 (X_dvd_iff.mp ((X_dvd_iff.mpr h).trans hg))
    have he := eq_C_of_natDegree_eq_zero (bivariateLaurent_unit_degree hg0 hu)
    have hdiv : C (g.coeff 0) ∣ F := he ▸ hg
    exact Polynomial.isUnit_iff.mpr ⟨_, hp _ hdiv, he.symm⟩
  refine ⟨not_isUnit_of_natDegree_pos _ hd, ?_⟩
  rintro g h rfl
  exact (hi.isUnit_or_isUnit (map_mul bivariateLaurent g h)).imp
    (unit g (dvd_mul_right ..)) (unit h (dvd_mul_left ..))

/-- Irreducibility on the torus implies irreducibility over the rational
function field. No primitivity of the given polynomial is required. -/
theorem cover_fraction_irreducible (hi : Irreducible (bivariateLaurent F))
    (h0 : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree) :
    Irreducible (F.map (algebraMap K[X] (FractionRing K[X]))) := by
  let _ : NormalizedGCDMonoid K[X] := Classical.choice inferInstance
  have hne : F ≠ 0 := ne_zero_of_natDegree_gt hd
  have hp : F.primPart.coeff 0 ≠ 0 := by
    intro h
    exact h0 (X_dvd_iff.mp ((X_dvd_iff.mpr h).trans F.primPart_dvd))
  have hd' : 0 < F.primPart.natDegree := by rwa [natDegree_primPart]
  rw [F.eq_C_content_mul_primPart, map_mul, irreducible_mul_iff] at hi
  have hi' := (hi.resolve_left fun h =>
    hd'.ne' (bivariateLaurent_unit_degree hp h.2)).1
  have hir := primitive_irreducible_of_laurent hi' hp hd' F.isPrimitive_primPart
  have hu : IsUnit (C (algebraMap K[X] (FractionRing K[X]) F.content)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (content_eq_zero_iff.not.mpr hne)))
  rw [F.eq_C_content_mul_primPart, Polynomial.map_mul, map_C, irreducible_isUnit_mul hu]
  exact (F.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map).mp hir

/-- Apply the criterion directly to the substitution y = x^a z^q. -/
theorem cyclic_cover_irreducible {a q : ℕ} (hq : 0 < q)
    (hi : Irreducible (bivariateLaurent (coverPoly a q F)))
    (h0 : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree) :
    Irreducible ((coverPoly a q F).map (algebraMap K[X] (FractionRing K[X]))) := by
  apply cover_fraction_irreducible hi
  · simpa [coverPoly_coeff a hq] using h0
  · rw [coverPoly_natDegree]
    exact Nat.mul_pos hq hd

end Schinzel
