module

public import Schinzel.ToricSheetDenominator
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

/-!
# Recognizing bounded poles at infinity after a field extension

Let v be the inverse of the parameter in an extension field. In a local
ring at infinity, v is a nonunit and v^deg(p) p is a unit for every
nonzero polynomial p. Thus regularity after multiplication by v^c
implies a pole of order at most c over the original field.
-/

namespace Schinzel.Toric
open Polynomial

variable {K E : Type*} [Field K] [Field E]

noncomputable def reciprocal (φ : FractionRing K[X] →+* E) : E :=
  (φ (algebraMap K[X] _ X))⁻¹

structure InfinityPlace (φ : FractionRing K[X] →+* E) (R : Subring E) : Prop where
  mem : reciprocal φ ∈ R
  nonunit : ¬ IsUnit (⟨reciprocal φ,mem⟩ : R)
  regular : ∀ p : K[X], p ≠ 0 →
    ∃ h : reciprocal φ ^ p.natDegree * φ (algebraMap K[X] _ p) ∈ R,
      IsUnit (⟨_,h⟩ : R)

theorem atInfinity_of_embedding {φ : FractionRing K[X] →+* E} {R : Subring E}
    (h : InfinityPlace φ R) {x : FractionRing K[X]} {c : ℕ}
    (hx : reciprocal φ ^ c * φ x ∈ R) : AtInfinity x c := by
  obtain ⟨u,b,hb,he⟩ := IsFractionRing.div_surjective K[X] x
  have hb' := nonZeroDivisors.ne_zero hb
  have heq : algebraMap K[X] _ b * x = algebraMap K[X] _ u := by
    rw [← he,mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb')]
  refine ⟨b,u,hb',heq,?_⟩
  by_cases hu : u = 0
  · simp [hu]
  by_contra! hh
  obtain ⟨hu',hu''⟩ := h.regular u hu
  obtain ⟨hb'',_⟩ := h.regular b hb'
  have hm := R.mul_mem (R.pow_mem h.mem (u.natDegree-(b.natDegree+c+1))) (R.mul_mem hb'' hx)
  apply h.nonunit
  apply isUnit_of_dvd_unit _ hu''
  refine ⟨⟨_,hm⟩,?_⟩
  apply Subtype.ext
  change reciprocal φ ^ u.natDegree * φ (algebraMap K[X] _ u) = reciprocal φ *
    (reciprocal φ ^ (u.natDegree-(b.natDegree+c+1)) * (_ * _))
  rw [← heq,map_mul]
  nth_rw 1 [show u.natDegree = u.natDegree-(b.natDegree+c+1)+b.natDegree+c+1 by omega]
  ring

end Schinzel.Toric
