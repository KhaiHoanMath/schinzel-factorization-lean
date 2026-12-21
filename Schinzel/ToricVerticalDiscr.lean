module

public import Schinzel.IntermediateVerticalTransfer
public import Schinzel.IntermediateLocalAJ
public import Schinzel.IntermediateCrossingsDvd

@[expose] public section

/-!
# Discriminant at a vertical branch

Passing from iterated to simultaneous series sends y^a to the
monomial with exponent a in the longitudinal coordinate and zero
in the transverse coordinate. The discriminant divides the derivative
resultant, including the constant case.
-/

namespace Schinzel.Toric
open Polynomial

theorem vertical_discr {L : Type*} [Field L] [CharZero L]
    (p : Polynomial (PowerSeries (PowerSeries L))) (_hp : p.Monic)
    (hz : ∃ a : ℕ, ∃ u, IsUnit u ∧
      p.resultant p.derivative = PowerSeries.C (PowerSeries.X^a) * u) :
    NormalCrossings (p.map (MvPowerSeries.optionEquivLeft Unit L).symm.toRingEquiv.toRingHom).discr := by
  let _ := charZero_of_injective_algebraMap
    (show Function.Injective (algebraMap L (MvPowerSeries (Option Unit) L)) from
      MvPowerSeries.C_injective)
  let e := (MvPowerSeries.optionEquivLeft Unit L).symm.toRingEquiv.toRingHom
  have hi : Function.Injective e := (MvPowerSeries.optionEquivLeft Unit L).symm.injective
  let q := p.map e
  have hr : NormalCrossings (q.resultant q.derivative) := by
    obtain ⟨a,u,hu,he⟩ := hz
    refine ⟨seriesIndex a 0,e u,hu.map e,?_⟩
    have hx : e (PowerSeries.C (PowerSeries.X^a)) =
        MvPowerSeries.monomial (seriesIndex a 0) 1 := by
      rw [← vertical_monomial]
      exact (MvPowerSeries.optionEquivLeft Unit L).symm_apply_apply _
    unfold q
    rw [derivative_map,natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,
      resultant_map_map,he,map_mul,hx]
  apply hr.of_dvd
  change q.discr ∣ q.resultant q.derivative
  rcases Nat.eq_zero_or_pos q.natDegree with hd|hd
  · rw [eq_C_of_natDegree_eq_zero hd,discr_C]
    exact one_dvd _
  rw [natDegree_derivative,resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)]
  exact dvd_mul_left _ _

end Schinzel.Toric
