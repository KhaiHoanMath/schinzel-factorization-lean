module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-!
# Elimination on a cyclic cover

The outer polynomial variable is the coordinate on the cover. Passing to
the fraction field of the inner variable detects nonvanishing of the
resultant. At a common point, evaluate the integral Bézout identity
before any leading coefficient can vanish under specialization.
-/

namespace Schinzel
open Polynomial

variable {K : Type*} [Field K] {F J : Polynomial (K[X])}

/-- Coprimality at the generic point suffices for a nonzero resultant
in the polynomial ring, with the original degree parameters. -/
theorem cover_resultant_ne_zero_of_coprime
    (hc : IsCoprime (F.map (algebraMap K[X] (FractionRing K[X])))
      (J.map (algebraMap K[X] (FractionRing K[X])))) :
    F.resultant J F.natDegree J.natDegree ≠ 0 := by
  have hi := IsFractionRing.injective K[X] (FractionRing K[X])
  have h := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi,
    resultant_map_map] at h
  exact fun hz => h (by rw [hz, map_zero])

/-- No nonzero polynomial of smaller outer degree can vanish identically
on the irreducible generic cover. -/
theorem cover_resultant_ne_zero
    (hf : Irreducible (F.map (algebraMap K[X] (FractionRing K[X]))))
    (hj : J ≠ 0) (hd : J.natDegree < F.natDegree) :
    F.resultant J F.natDegree J.natDegree ≠ 0 := by
  apply cover_resultant_ne_zero_of_coprime
  apply hf.coprime_iff_not_dvd.mpr
  intro h
  have hi := IsFractionRing.injective K[X] (FractionRing K[X])
  have hne : J.map (algebraMap K[X] (FractionRing K[X])) ≠ 0 := by
    exact (Polynomial.map_eq_zero_iff hi).not.mpr hj
  have hle := natDegree_le_of_dvd h hne
  rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi] at hle
  exact hd.not_ge hle

/-- Every common point of the two equations projects to a root of their
resultant, even at values where one or both degrees drop. -/
theorem cover_resultant_root {L : Type*} [Field L] [Algebra K L]
    (hF : 0 < F.natDegree) (x y : L)
    (hf : F.eval₂ (eval₂RingHom (algebraMap K L) x) y = 0)
    (hj : J.eval₂ (eval₂RingHom (algebraMap K L) x) y = 0) :
    (F.resultant J F.natDegree J.natDegree).eval₂ (algebraMap K L) x = 0 := by
  obtain ⟨A, B, _, _, he⟩ :=
    exists_mul_add_mul_eq_C_resultant F J le_rfl le_rfl (Or.inl hF.ne')
  have h := congrArg (eval₂ (eval₂RingHom (algebraMap K L) x) y) he
  rw [eval₂_add, eval₂_mul, eval₂_mul, hf, hj, zero_mul, zero_mul, zero_add, eval₂_C] at h
  exact h.symm

end Schinzel
