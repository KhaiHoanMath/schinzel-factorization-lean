module

public import Schinzel.RelativeTower
public import Schinzel.RelativeIntegral
public import Schinzel.RelativeIntegralBasis
public import Schinzel.RelativeAssociated

@[expose] public section

/-!
# The index formula for an integral equation

The upper truncations of a possibly nonmonic equation give an
integral family with the polynomial discriminant as relative
discriminant. Multiplying by an integral basis of the base field
produces a full family of algebraic integers over the rationals.
-/

namespace Schinzel
open Polynomial NumberField

theorem relative_index {K E : Type*} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] {P : (𝓞 K)[X]} (pb : PowerBasis K E) (hx : pb.gen ≠ 0)
    (hi : Irreducible (P.map (algebraMap (𝓞 K) K)))
    (hr : aeval pb.gen (P.map (algebraMap (𝓞 K) K)) = 0) :
    ∃ m : ℤ, (NumberField.discr K : ℚ) ^ (P.map (algebraMap (𝓞 K) K)).natDegree *
      Algebra.norm ℚ (P.map (algebraMap (𝓞 K) K)).discr =
        (m : ℚ)^2 * (NumberField.discr E : ℚ) := by
  let _ : Module.Finite K E := Module.Finite.of_restrictScalars_finite ℚ K E
  let f := P.map (algebraMap (𝓞 K) K)
  have ha : Associated (minpoly K pb.gen) f :=
    (minpoly.irreducible pb.isIntegral_gen).associated_of_dvd hi (minpoly.dvd K pb.gen hr)
  have hd : f.natDegree = Fintype.card (Fin pb.dim) := by
    rw [Fintype.card_fin, ← pb.natDegree_minpoly]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha.symm)
  have hc (j : ℕ) : IsIntegral ℤ (algebraMap K E (f.coeff j)) := by
    rw [show f = _ from rfl, coeff_map]
    exact map_isIntegral_int (algebraMap K E) (P.coeff j).2
  rw [NumberField.coe_discr, hd, ← relativeRow_discr_eq pb hi hr, ← discr_tower_family]
  apply discr_integral_family
  · rw [Fintype.card_prod, ← Module.finrank_eq_card_basis (integralBasis K),
      Fintype.card_fin, ← pb.finrank, Module.finrank_mul_finrank]
  · rintro ⟨i,j⟩
    refine IsIntegral.mul ?_ (relativeRow_integral hx hr hc j.val)
    rw [integralBasis_apply]
    exact map_isIntegral_int (algebraMap K E) (RingOfIntegers.basis K i).2

end Schinzel
