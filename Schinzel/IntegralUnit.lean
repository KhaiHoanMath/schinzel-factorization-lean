module

public import Schinzel.RootNorm
public import Mathlib.NumberTheory.NumberField.Norm

@[expose] public section

/-!
# The unit case of prime divisibility

Suppose that the ratio of the extreme coefficients is a root of unity.
The relative norm of an integral root then lies in the unit group. Thus
the root, and any radical of that root in its own field, are units.
-/

namespace Schinzel
open NumberField Polynomial

variable {K L : Type*} [Field K] [Field L] [CharZero K]

/-- The inverse of an algebraic integer of finite-order relative norm
is integral. The extension need not be normal. -/
theorem integral_inv_of_norm_torsion [Algebra K L] [FiniteDimensional K L]
    {x : L} (hx : IsIntegral ℤ x) (ht : IsOfFinOrder (Algebra.norm K x)) :
    IsIntegral ℤ (x⁻¹) := by
  let u : 𝓞 L := ⟨x, hx⟩
  have hfin : IsOfFinOrder (NumberField.RingOfIntegers.norm K u) := by
    obtain ⟨m, hm, he⟩ := ht.exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
    rw [NumberField.RingOfIntegers.ext_iff, NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow,
      NumberField.RingOfIntegers.coe_eq_algebraMap, map_one]
    exact he
  have hu := (NumberField.RingOfIntegers.isUnit_norm K).mp hfin.isUnit
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have he : x * (v : L) = 1 := by
    have h := congrArg (algebraMap (𝓞 L) L) hv
    rw [map_mul, map_one] at h
    exact h
  rw [← eq_inv_of_mul_eq_one_right he]
  exact v.2

variable {f : K[X]} [hf : Fact (Irreducible f)]

theorem integral_inv_root_of_torsion_ratio (ht : IsOfFinOrder (f.coeff 0 / f.leadingCoeff))
    (hx : IsIntegral ℤ (AdjoinRoot.root f)) :
    IsIntegral ℤ (AdjoinRoot.root f)⁻¹ := by
  let _ : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hf.out.ne_zero).basis
  apply integral_inv_of_norm_torsion (K := K) hx
  rw [norm_adjoinRoot hf.out.ne_zero]
  have hs : IsOfFinOrder (-1 : K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  exact hs.pow.mul ht

theorem integral_pair_of_root_power (ht : IsOfFinOrder (f.coeff 0 / f.leadingCoeff))
    (hx : IsIntegral ℤ (AdjoinRoot.root f)) {z : AdjoinRoot f} {p : ℕ}
    (hp : 0 < p) (hz : z ^ p = AdjoinRoot.root f) :
    IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹ := by
  refine ⟨IsIntegral.of_pow hp (hz.symm ▸ hx), IsIntegral.of_pow hp ?_⟩
  rw [inv_pow, hz]
  exact integral_inv_root_of_torsion_ratio ht hx

end Schinzel
