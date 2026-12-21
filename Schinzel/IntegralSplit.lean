module

public import Schinzel.BoxWidth
public import Schinzel.ReciprocalEnds
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

/-!
# Descent of a rational reciprocal splitting to the integers

A Laurent factor with nonzero ordinary constant term divides the
ordinary polynomial already before localization. Taking its primitive
integral representative gives an integral divisor by Gauss's lemma.
-/

noncomputable section
namespace Schinzel
open Polynomial IsLocalization
open scoped nonZeroDivisors

namespace IntegralSplit

theorem primitive_associate {f : ℚ[X]} (hf : f ≠ 0) :
    ∃ a : ℤ[X], a.IsPrimitive ∧ Associated f (a.map (algebraMap ℤ ℚ)) := by
  let p := integerNormalization ℤ⁰ f
  have hp : p ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp hf
  obtain ⟨d, hd, he⟩ := integerNormalization_spec ℤ⁰ f
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at he
  have hu (x : ℤ) (hx : x ≠ 0) : IsUnit (C (algebraMap ℤ ℚ x)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mpr hx))
  have ha : Associated f (p.map (algebraMap ℤ ℚ)) := by
    rw [show p = _ from rfl, he]
    exact associated_unit_mul_right _ _ (hu d (nonZeroDivisors.ne_zero hd))
  refine ⟨p.primPart, p.isPrimitive_primPart, ha.trans ?_⟩
  conv => lhs; rw [p.eq_C_content_mul_primPart, Polynomial.map_mul, map_C]
  exact associated_unit_mul_left _ _ (hu _ (mt content_eq_zero_iff.mp hp))

theorem pos_of_nonunit {a : ℤ[X]} {A : LaurentPolynomial ℚ}
    (ha : Associated A (a.map (algebraMap ℤ ℚ)).toLaurent) (hne : A ≠ 0)
    (hu : ¬IsUnit A) : 0 < a.natDegree := by
  apply Nat.pos_of_ne_zero
  intro h
  have hc := eq_C_of_natDegree_eq_zero h
  rw [hc, map_C] at ha
  have hn : algebraMap ℤ ℚ (a.coeff 0) ≠ 0 := by
    intro he
    apply ha.ne_zero_iff.mp hne
    rw [he, map_zero, map_zero]
  exact hu (ha.isUnit_iff.mpr ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn)).map toLaurent))

/-- Lift a rational Laurent splitting, preserving the individual factors
up to units. The integral content is absorbed by the second factor. -/
theorem lift_split {F : ℤ[X]} (h0 : F.coeff 0 ≠ 0) {A B : LaurentPolynomial ℚ}
    (h : Associated (F.map (algebraMap ℤ ℚ)).toLaurent (A * B))
    (ha : ¬IsUnit A) (hb : ¬IsUnit B) :
    ∃ a b : ℤ[X], F = a * b ∧ 0 < a.natDegree ∧ 0 < b.natDegree ∧
      Associated A (a.map (algebraMap ℤ ℚ)).toLaurent ∧
      Associated B (b.map (algebraMap ℤ ℚ)).toLaurent := by
  have hn : (F.map (algebraMap ℤ ℚ)).toLaurent ≠ 0 := by
    apply toLaurent_ne_zero.mpr
    intro he
    have h' := congrArg (fun P : ℚ[X] => P.coeff 0) he
    rw [coeff_map, coeff_zero, map_eq_zero_iff _ (IsFractionRing.injective ℤ ℚ)] at h'
    exact h0 h'
  obtain ⟨hA,hB⟩ := mul_ne_zero_iff.mp (h.ne_zero_iff.mp hn)
  obtain ⟨f, k, hf, he⟩ := exists_ordinary_shift hA
  have hAf : Associated A f.toLaurent := by
    rw [he]
    exact associated_mul_unit_left _ _ (LaurentPolynomial.isUnit_T k)
  have hdf : f ∣ F.map (algebraMap ℤ ℚ) := (RankOne.toLaurent_dvd_iff hf).mp
    (hAf.symm.dvd.trans ((dvd_mul_right A B).trans h.symm.dvd))
  obtain ⟨a, hp, hfa⟩ := primitive_associate (f := f) (by rintro rfl; simp at hf)
  obtain ⟨b, hab⟩ := hp.dvd_of_fraction_map_dvd_fraction_map (hfa.symm.dvd.trans hdf)
  have hAa := hAf.trans (hfa.map toLaurent)
  have h' := h.symm
  rw [hab, Polynomial.map_mul, map_mul] at h'
  have hBb := h'.of_mul_left hAa hA
  exact ⟨a, b, hab, pos_of_nonunit hAa hA ha, pos_of_nonunit hBb hB hb, hAa, hBb⟩

end IntegralSplit

/-- If the first rational Laurent factor is reciprocal, the corresponding
integral factor has equal endpoint coefficients up to sign. -/
theorem integral_split {F : ℤ[X]} (h0 : F.coeff 0 ≠ 0) {A B : LaurentPolynomial ℚ}
    (h : Associated (F.map (algebraMap ℤ ℚ)).toLaurent (A * B))
    (ha : ¬IsUnit A) (hb : ¬IsUnit B) (hr : Reciprocal A) :
    ∃ a b : ℤ[X], F = a * b ∧ 0 < a.natDegree ∧ 0 < b.natDegree ∧
      (a.coeff 0 = a.leadingCoeff ∨ a.coeff 0 = -a.leadingCoeff) := by
  obtain ⟨a, b, he, hda, hdb, hAa, _⟩ := IntegralSplit.lift_split h0 h ha hb
  change constantCoeff F ≠ 0 at h0
  rw [he, map_mul] at h0
  refine ⟨a, b, he, hda, hdb, reciprocal_endpoints (left_ne_zero_of_mul h0) ?_⟩
  exact hAa.symm.trans (hr.trans (hAa.map _))

end Schinzel
