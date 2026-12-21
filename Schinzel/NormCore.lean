module

public import Schinzel.ScalarCore
public import Schinzel.NormFlip

@[expose] public section

/-!
# Descending irreducibility from the rational norm

All conjugates of a torsion-free Laurent polynomial are coprime to each
binomial T^m − 1. Their product therefore divides the torsion-free part
of the rational norm of any multiple. Since the norm reflects units,
irreducibility of that part descends to a nonunit core.
-/

namespace Schinzel
open AddMonoidAlgebra

variable {K : Type*} [Field K] [NumberField K] {P : LaurentPolynomial K}

/-- The norm is a unit exactly when the original polynomial is a unit. -/
theorem isUnit_rationalNorm_iff : IsUnit (rationalNorm P) ↔ IsUnit P := by
  constructor
  · intro h
    exact isUnit_of_dvd_unit (NormFlip.dvd_orbit P)
      (h.map (mapRingHom ℤ (algebraMap ℚ K)))
  · intro h
    apply (map_coeff_isUnit_iff (algebraMap ℚ (AlgebraicClosure K)) _).mp
    rw [rationalNorm_spec, ← isCoprime_zero_right]
    exact IsCoprime.prod_left fun σ _ => isCoprime_zero_right.mpr
      (h.map (mapRingHom ℤ σ.toRingHom))

/-- A factorization into nonunits would give one after taking norms. -/
theorem irreducible_of_rationalNorm (hi : Irreducible (rationalNorm P)) :
    Irreducible P := by
  refine ⟨fun h => hi.not_isUnit (isUnit_rationalNorm_iff.mpr h), ?_⟩
  intro A B he
  have h := hi.isUnit_or_isUnit ((congrArg rationalNorm he).trans (rationalNorm_mul A B))
  exact h.imp isUnit_rationalNorm_iff.mp isUnit_rationalNorm_iff.mp

/-- Removing the torsion factors before taking norms introduces no
torsion factors in the product of conjugates. -/
theorem TorsionFreePart.rationalNorm (hf : TorsionFreePart P) :
    TorsionFreePart (Schinzel.rationalNorm P) := by
  apply (map_coeff_free_iff (algebraMap ℚ (AlgebraicClosure K)) _).mp
  rw [rationalNorm_spec]
  intro j
  exact IsCoprime.prod_left fun σ _ => (map_coeff_free_iff σ.toRingHom P).mpr hf j

theorem irreducible_core_of_rationalNorm (hp : P ≠ 0) (hu : ¬ IsUnit (core P))
    (hi : Irreducible (core (rationalNorm P))) : Irreducible (core P) := by
  have hn : rationalNorm P ≠ 0 := by
    intro h
    have he := rationalNorm_spec P
    rw [h, map_zero] at he
    exact (Finset.prod_ne_zero_iff.mpr fun σ _ =>
      (map_ne_zero_iff _ (laurent_map_injective σ.toRingHom)).mpr hp) he.symm
  have hc := isCore_core hp
  have hd : rationalNorm (core P) ∣ core (rationalNorm P) := by
    apply (isCore_core hn).greatest hc.free.rationalNorm
    obtain ⟨Q, he⟩ := hc.dvd
    exact ⟨rationalNorm Q, (congrArg rationalNorm he).trans (rationalNorm_mul _ _)⟩
  have ha := (hi.dvd_iff.mp hd).resolve_left (fun h => hu (isUnit_rationalNorm_iff.mp h))
  exact irreducible_of_rationalNorm (ha.irreducible hi)

end Schinzel
