module

public import Schinzel.CoverLaurent
public import Schinzel.CoverResultant
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-!
# Nonvanishing on the plane model

A primitive polynomial has no identically zero fibre, since the
kernel of specialization on the coefficient ring is principal.
In characteristic zero the derivative resultant is nonzero by
irreducibility on the generic fibre. Both facts pass to any
extension field, even when irreducibility does not.
-/

namespace Schinzel
open Polynomial
open Submodule.IsPrincipal

variable {K E : Type*} [Field K] [Field E] {F : Polynomial (K[X])}

/-- A homomorphism on K[x] cannot annihilate all coefficients of a
primitive polynomial. -/
theorem fibre_map_ne_zero (hp : F.IsPrimitive) (φ : K[X] →+* E) : F.map φ ≠ 0 := by
  intro h
  let I := RingHom.ker φ
  have hd : C (generator I) ∣ F := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply (mem_iff_generator_dvd I).mp
    change φ (F.coeff i) = 0
    rw [← coeff_map, h, coeff_zero]
  have hu := (hp _ hd).map φ
  exact hu.ne_zero (generator_mem I)

theorem fibre_not_identically_zero (hp : F.IsPrimitive) (x : K) :
    F.map (evalRingHom x) ≠ 0 := fibre_map_ne_zero hp _

theorem fibre_not_identically_zero_map (φ : K →+* E) (hp : F.IsPrimitive) (x : E) :
    (F.map (mapRingHom φ)).map (evalRingHom x) ≠ 0 := by
  rw [Polynomial.map_map]
  exact fibre_map_ne_zero hp _

theorem fibre_resultant_ne_zero [CharZero K]
    (hi : Irreducible (bivariateLaurent F)) (h0 : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree) :
    F.resultant F.derivative F.natDegree (F.natDegree - 1) ≠ 0 := by
  have h := cover_resultant_ne_zero (cover_fraction_irreducible hi h0 hd)
    (derivative_eq_zero.not.mpr hd.ne') (natDegree_derivative_lt hd.ne')
  rwa [natDegree_derivative] at h

theorem fibre_resultant_ne_zero_map [CharZero K] (φ : K →+* E)
    (hi : Irreducible (bivariateLaurent F)) (h0 : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree) :
    let G := F.map (mapRingHom φ)
    G.resultant G.derivative G.natDegree (G.natDegree - 1) ≠ 0 := by
  have hφ : Function.Injective (mapRingHom φ) := Polynomial.map_injective φ φ.injective
  dsimp only
  rw [derivative_map, natDegree_map_eq_of_injective hφ, resultant_map_map]
  exact (map_ne_zero_iff _ hφ).mpr (fibre_resultant_ne_zero hi h0 hd)

end Schinzel
