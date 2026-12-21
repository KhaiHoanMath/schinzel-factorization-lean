module

public import Schinzel.IntermediateCrossingsDvd

@[expose] public section

/-!
# Discriminants under a common scaling of the roots

Removing a factor common to all roots preserves the normal crossing
condition. The derivative resultant acquires a power of that factor,
and the sign in the definition of the discriminant is unchanged.
-/

namespace Schinzel.Toric
open Polynomial

theorem monic_discr_scaleRoots {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {q : Polynomial R} (hm : q.Monic) (hd : 0 < q.natDegree) (a : R) :
    (q.scaleRoots a).discr = a^(q.natDegree * (q.natDegree-1)) * q.discr := by
  have hd' : 0 < (q.scaleRoots a).natDegree := by rwa [natDegree_scaleRoots]
  have he : (q.scaleRoots a).derivative = q.derivative.scaleRoots a := by
    ext i
    rw [coeff_derivative,coeff_scaleRoots,coeff_scaleRoots,coeff_derivative,natDegree_derivative]
    rw [show q.natDegree - (i+1) = q.natDegree - 1 - i by omega,mul_right_comm]
  have hr := resultant_scaleRoots q q.derivative a
  rw [← he,natDegree_derivative,natDegree_derivative,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hd'),
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hd),natDegree_scaleRoots,
    leadingCoeff_scaleRoots,hm.leadingCoeff,mul_one,mul_left_comm] at hr
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hr

theorem normalCrossings_scale {σ L : Type*} [Field L] [CharZero L]
    {q : Polynomial (MvPowerSeries σ L)} (hm : q.Monic) (hd : 2 ≤ q.natDegree)
    (a : MvPowerSeries σ L) (ho : NormalCrossings (q.scaleRoots a).discr) :
    NormalCrossings q.discr := by
  let _ : IsDomain (MvPowerSeries σ L) := NoZeroDivisors.to_isDomain _
  let _ := charZero_of_injective_ringHom (MvPowerSeries.C_injective (σ := σ) (R := L))
  apply ho.of_dvd
  rw [monic_discr_scaleRoots hm (by omega)]
  exact dvd_mul_left _ _

end Schinzel.Toric
