module

public import Schinzel.FibreResultantMatrix
public import Schinzel.FibreResultantRank

@[expose] public section

/-!
# Order of the derivative resultant at a singular fibre

A loss of b in the degree in y and a gcd of degree g on the fibre
force at least b + g zeros of the resultant, counted with multiplicity.
The degree parameters are fixed before specializing x.
-/

namespace Schinzel
open Polynomial
open scoped Classical

variable {K : Type*} [Field K]

theorem fibre_resultant_dvd (F : Polynomial (K[X])) (x : K)
    (hf : F.map (evalRingHom x) ≠ 0) :
    (X - C x) ^ (F.natDegree - (F.map (evalRingHom x)).natDegree +
      (gcd (F.map (evalRingHom x)) (F.map (evalRingHom x)).derivative).natDegree) ∣
    F.resultant F.derivative F.natDegree (F.natDegree - 1) := by
  apply det_dvd_of_specialized_rank
  rw [← sylvester_map_map, ← derivative_map, Fintype.card_fin]
  exact fibre_sylvester_rank _ natDegree_map_le hf

theorem fibre_order (F : Polynomial (K[X])) (x : K) (_hd : 0 < F.natDegree)
    (hf : F.map (evalRingHom x) ≠ 0)
    (hR : F.resultant F.derivative F.natDegree (F.natDegree - 1) ≠ 0) :
    F.natDegree - (F.map (evalRingHom x)).natDegree +
      (gcd (F.map (evalRingHom x)) (F.map (evalRingHom x)).derivative).natDegree ≤
    (F.resultant F.derivative F.natDegree (F.natDegree - 1)).rootMultiplicity x :=
  (le_rootMultiplicity_iff hR).mpr (fibre_resultant_dvd F x hf)

end Schinzel
