module

public import Schinzel.DiscriminantHeight
public import Schinzel.DiscriminantScale
public import Mathlib.FieldTheory.Separable

@[expose] public section

/-!
# Invariance of the normalized discriminant

Changing the equation by a nonzero scalar preserves its normalized
discriminant at every finite place. In characteristic zero an
irreducible equation has nonzero discriminant by separability.
-/

namespace Schinzel
open Polynomial NumberField

theorem irreducible_discr_ne_zero {K : Type*} [Field K] [CharZero K]
    {H : K[X]} (hi : Irreducible H) : H.discr ≠ 0 := by
  have h := resultant_ne_zero H H.derivative hi.separable
  rw [natDegree_derivative, resultant_deriv (natDegree_pos_iff_degree_pos.mp hi.natDegree_pos)] at h
  exact right_ne_zero_of_mul h

variable {K : Type*} [Field K] [NumberField K]

theorem finite_discr_associated {H P : K[X]} (ha : Associated H P)
    (hh : 0 < H.natDegree) (v : FinitePlace K) :
    v H.discr / gauss v H ^ (2 * (H.natDegree - 1)) =
    v P.discr / gauss v P ^ (2 * (P.natDegree - 1)) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hc' := isUnit_iff_ne_zero.mp hc
  have hvc : v c ≠ 0 := (v.val.pos hc').ne'
  rw [← he, mul_comm H, discr_C_mul H hh c hc', natDegree_C_mul hc', gauss_mul, gauss_C,
    map_mul, map_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hvc)]

theorem discriminantHeight_associated {H P : K[X]} (ha : Associated H P)
    (hh : 0 < H.natDegree) : discriminantHeight H = discriminantHeight P := by
  unfold discriminantHeight
  simp_rw [finite_discr_associated ha hh]

end Schinzel
