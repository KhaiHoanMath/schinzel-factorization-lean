module

public import Schinzel.Smyth
public import Schinzel.MahlerPower

@[expose] public section

/-!
# A Mahler gap for nonreciprocal algebraic units

For an algebraic unit, the reverse of the minimal polynomial of the
inverse gives an annihilating polynomial of constant term one. This
permits the use of the integral nonreciprocal Mahler measure bound.
-/

namespace Schinzel
open Polynomial

variable {L : Type*} [Field L] [CharZero L] {z : L}

/-- The constant term of the integral minimal polynomial of an algebraic
unit is a unit in ℤ. -/
theorem minpoly_isUnit_coeff_zero (hz : z ≠ 0) (hi : IsIntegral ℤ z)
    (hi' : IsIntegral ℤ z⁻¹) : IsUnit ((minpoly ℤ z).coeff 0) := by
  let _ := invertibleOfNonzero (inv_ne_zero hz)
  have he := (eval₂_reverse_eq_zero_iff (algebraMap ℤ L) z⁻¹ (minpoly ℤ z⁻¹)).mpr
    (by rw [← aeval_def, minpoly.aeval])
  rw [invOf_eq_inv, inv_inv, ← aeval_def] at he
  have hd := map_dvd (constantCoeff : ℤ[X] →+* ℤ) (minpoly.isIntegrallyClosed_dvd hi he)
  rw [constantCoeff_apply, constantCoeff_apply, coeff_zero_reverse,
    (minpoly.monic hi').leadingCoeff] at hd
  exact isUnit_of_dvd_one hd

/-- A degree-independent lower bound on the absolute Mahler measure of
an algebraic unit that is not conjugate to its inverse. -/
theorem integral_unit_nonreciprocal_mahler (hz : z ≠ 0) (hi : IsIntegral ℤ z)
    (hi' : IsIntegral ℤ z⁻¹) (hn : ¬Associated (minpoly ℤ z) (minpoly ℤ z).reverse) :
    5 / 4 ≤ ((minpoly ℤ z).map (algebraMap ℤ ℂ)).mahlerMeasure ^ 2 :=
  mahler_nonreciprocal _ (minpoly.monic hi) (minpoly_isUnit_coeff_zero hz hi hi') hn

open Filter Topology in
/-- If a relative minimal polynomial of an algebraic unit has sufficiently
small measure at every embedding of the ground field, then the absolute
minimal polynomial is reciprocal up to sign. The threshold depends only
on the number of complex embeddings of the ground field. -/
theorem smyth_threshold (K : Type*) [Field K] [NumberField K] :
    ∃ δ : ℝ, 1 < δ ∧ ∀ {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E] (x : E),
      x ≠ 0 → IsIntegral ℤ x → IsIntegral ℤ x⁻¹ →
      (∀ σ : K →+* ℂ, ((minpoly K x).map σ).mahlerMeasure < δ) →
      Associated (minpoly ℤ x) (minpoly ℤ x).reverse := by
  let N := Fintype.card (K →+* ℂ)
  have hlim : ∀ᶠ r : ℝ in 𝓝 1, (r ^ N) ^ 2 < 5 / 4 :=
    ((continuousAt_id.pow N).pow 2).eventually_lt continuousAt_const (by norm_num)
  have hright : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  obtain ⟨δ, hδ, h⟩ := (hright.and (hlim.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ, hδ, ?_⟩
  intro E _ _ _ x hx hi hi' hσ
  let _ : NumberField E := NumberField.of_module_finite K E
  have hprod := absolute_mahler_le_prod K x
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq] at hprod
  by_contra hn
  apply h.not_ge
  refine (integral_unit_nonreciprocal_mahler hx hi hi' hn).trans ?_
  apply pow_le_pow_left₀ (mahlerMeasure_nonneg _)
  refine hprod.trans ?_
  rw [show N = (Finset.univ : Finset (K →+* ℂ)).card from Finset.card_univ.symm,
    ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => mahlerMeasure_nonneg _) (fun v _ => (hσ v).le)

end Schinzel
