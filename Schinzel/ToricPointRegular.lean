module

public import Schinzel.ToricLocalPoints
public import Mathlib.RingTheory.Localization.NumDen

@[expose] public section

/-!
# Recognizing regular rational functions after a branch extension

A reduced denominator cannot vanish at the centre if its rational
function belongs to the local ring upstairs. A common zero of the
numerator and denominator would contradict the Bézout identity,
which remains valid after the change of coordinates.
-/

namespace Schinzel.Toric
open Polynomial Hensel IsFractionRing

variable {K L : Type*} [Field K] [Field L] {F : GraphFactor K} {x : AlgebraicClosure K}

theorem denominator_identity (z : FractionRing K[X]) :
    algebraMap K[X] _ (den K[X] z) * z = algebraMap K[X] _ (num K[X] z) := by
  rw [mul_comm]
  exact num_mul_den_eq_num_iff_eq.mpr rfl

theorem regular_denominator (φ : FractionRing K[X] →+* L) (R : Subring L)
    (h : ∀ p : K[X], ∃ h : φ (algebraMap K[X] _ p) ∈ R,
      aeval x p ≠ 0 ↔ IsUnit (⟨φ (algebraMap K[X] _ p),h⟩ : R))
    {z : FractionRing K[X]} (hz : φ z ∈ R) :
    aeval x (den K[X] z : K[X]) ≠ 0 := by
  let b := (den K[X] z : K[X])
  let u := num K[X] z
  have hc : IsCoprime u b := isRelPrime_iff_isCoprime.mp (num_den_reduced K[X] z)
  obtain ⟨p,q,hpq⟩ := hc
  obtain ⟨hb,hu⟩ := h b
  apply hu.mpr
  let ψ := φ.comp (algebraMap K[X] (FractionRing K[X]))
  have hh (r : K[X]) : ψ r ∈ R := (h r).choose
  refine isUnit_iff_exists_inv.mpr ⟨⟨ψ p * φ z + ψ q,add_mem (mul_mem (hh p) hz) (hh q)⟩,?_⟩
  apply Subtype.ext
  change ψ b * (ψ p * φ z + ψ q) = 1
  have he : ψ b * φ z = ψ u := by
    exact (map_mul φ _ _).symm.trans (congrArg φ (denominator_identity z))
  rw [mul_add,mul_left_comm,he,mul_comm (ψ b),← map_mul,← map_mul,← map_add,hpq,map_one]

theorem pointRegular_of_embedding (φ : FractionRing K[X] →+* L) (R : Subring L)
    (h : ∀ p : K[X], ∃ h : φ (algebraMap K[X] _ p) ∈ R,
      aeval x p ≠ 0 ↔ IsUnit (⟨φ (algebraMap K[X] _ p),h⟩ : R))
    (hf : ∀ r j, φ ((layer F r).coeff j) ∈ R) :
    PointRegular F x :=
  fun r j => ⟨_,_,regular_denominator φ R h (hf r j),denominator_identity _⟩

end Schinzel.Toric
