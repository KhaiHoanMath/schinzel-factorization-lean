module

public import Schinzel.IntermediateCrossingsDvd

@[expose] public section

/-!
# The discriminant of a positive-degree monic factor

One application of multiplicativity in each argument suffices to
prove the required divisibility of discriminants.
-/

namespace Schinzel.Toric
open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {f g : R[X]}

lemma monic_discr_dvd_mul (hf : f.Monic) (hg : g.Monic)
    (hd : 0 < f.natDegree) (he : 0 < g.natDegree) : f.discr ∣ (f*g).discr := by
  have hfg : 0 < (f*g).natDegree := by rw [hf.natDegree_mul hg]; omega
  have hv : f.discr ∣ resultant (f*g) (f*g).derivative
      (f*g).natDegree ((f*g).natDegree - 1) := by
    rw [hf.natDegree_mul hg,resultant_mul_left _ _ _ _ (by rw [natDegree_derivative,
      hf.natDegree_mul hg])]
    refine dvd_mul_of_dvd_left ?_ _
    rw [derivative_mul,resultant_add_mul_right _ _ _ _ _ (by rw [natDegree_derivative]; omega)
      le_rfl,show f.natDegree + g.natDegree - 1 = f.derivative.natDegree + g.natDegree by
        rw [natDegree_derivative]; omega,resultant_mul_right _ _ _ _ le_rfl]
    refine dvd_mul_of_dvd_left ?_ _
    rw [natDegree_derivative,resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)]
    exact dvd_mul_left _ _
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hfg),(hf.mul hg).leadingCoeff,mul_one]
    at hv
  exact (isUnit_one.neg.pow _).dvd_mul_left.mp hv

end Schinzel.Toric
