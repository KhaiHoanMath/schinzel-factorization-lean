module

public import Schinzel.IntermediateIteratedExpansion
public import Schinzel.ToricVerticalDiscr

@[expose] public section

/-!
# A single classical Abhyankar–Jung input

At a vertical divisor the resultant is nonzero modulo the transverse
parameter. This remains true after a power substitution in the
longitudinal coordinate. We may therefore descend the simultaneous
splitting to a substitution in the longitudinal parameter alone.
-/

namespace Schinzel.Toric
open Polynomial

variable {L : Type*} [Field L] {m : ℕ}

lemma vertical_specialization (hm : m ≠ 0) (p : Polynomial (PowerSeries (PowerSeries L)))
    (hz : ∃ a : ℕ, ∃ u, IsUnit u ∧ p.resultant p.derivative =
      PowerSeries.C (PowerSeries.X^a) * u) :
    let q := p.map (PowerSeries.map (PowerSeries.expand m hm).toRingHom)
    PowerSeries.constantCoeff (q.resultant q.derivative) ≠ 0 := by
  obtain ⟨a,u,hu,he⟩ := hz
  have hi := series_expand_injective (R := L) hm
  have hj := PowerSeries.map_injective _ hi
  dsimp only
  rw [derivative_map,natDegree_map_eq_of_injective hj,natDegree_map_eq_of_injective hj,
    resultant_map_map,← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
    map_ne_zero_iff _ hi,PowerSeries.coeff_zero_eq_constantCoeff_apply,he,map_mul,
    PowerSeries.constantCoeff_C]
  exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)
    (hu.map PowerSeries.constantCoeff).ne_zero

theorem ClassicalAJ.vertical [IsAlgClosed L] [CharZero L] (h : ClassicalAJ L) : VerticalAJ L := by
  intro p hp hz
  obtain ⟨m,hm,hs⟩ := h.iterated p hp (vertical_discr p hp hz)
  let _ : NeZero m := ⟨hm⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L m
  have hζ' : IsPrimitiveRoot (PowerSeries.C ζ) m :=
    hζ.map_of_injective PowerSeries.C_injective
  exact ⟨m,hm,transverse_descent hm hζ' (hp.map _) (vertical_specialization hm p hz) hs⟩

theorem ClassicalAJ.localAJ [IsAlgClosed L] [CharZero L] (h : ClassicalAJ L) :
    LocalAbhyankarJung L := ⟨h,h.vertical⟩

end Schinzel.Toric
