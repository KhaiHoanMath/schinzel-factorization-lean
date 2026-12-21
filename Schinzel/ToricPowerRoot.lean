module

public import Schinzel.ToricCornerSimple
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section

/-!
# Roots of a series with normal crossings

Lift an m-th root of the nonzero constant coefficient to a univariate
series first. Substitution of the remaining terms then works in any
number of variables. The monomial becomes an m-th power after expansion.
-/

namespace Schinzel.Toric
open Polynomial

variable {L σ : Type*} [Field L] [IsAlgClosed L] [CharZero L] {m : ℕ}

private theorem series_root (hm : m ≠ 0) {c : L} (hc : c ≠ 0) :
    ∃ w : PowerSeries L, w^m = PowerSeries.C c + PowerSeries.X := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hm)
  have hz' : z ≠ 0 := fun he => hc (by rw [← hz,he,zero_pow hm])
  let p := X^m - C (PowerSeries.C c + PowerSeries.X)
  have hp : p.map PowerSeries.constantCoeff = X^m - C c := by
    unfold p
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,map_add,
      PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,add_zero]
  have hr : (p.map PowerSeries.constantCoeff).IsRoot z := by
    rw [hp,IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,hz,sub_self]
  have hd : IsUnit ((p.map PowerSeries.constantCoeff).derivative.eval z) := by
    rw [hp,derivative_sub,derivative_C,sub_zero,derivative_X_pow,eval_mul,eval_C,
      eval_pow,eval_X]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hm) (pow_ne_zero _ hz'))
  obtain ⟨w,hw,_⟩ := simpleSeriesLift (monic_X_pow_sub_C _ hm) hr hd
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at hw
  exact ⟨w,hw⟩

theorem exists_unit_root (hm : m ≠ 0) {u : MvPowerSeries σ L} (hu : IsUnit u) :
    ∃ v : MvPowerSeries σ L, v^m = u := by
  let c := MvPowerSeries.constantCoeff u
  let a := u - MvPowerSeries.C c
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero
    (by simp only [a,c,map_sub,MvPowerSeries.constantCoeff_C,sub_self])
  obtain ⟨w,hw⟩ := series_root hm (show c ≠ 0 from (hu.map MvPowerSeries.constantCoeff).ne_zero)
  refine ⟨PowerSeries.substAlgHom ha w,?_⟩
  rw [← map_pow,hw,map_add,PowerSeries.substAlgHom_X]
  rw [PowerSeries.coe_substAlgHom]
  rw [PowerSeries.subst_C,add_comm]
  exact sub_add_cancel _ _

theorem exists_crossing_root (hm : m ≠ 0) (n : σ →₀ ℕ)
    {u : MvPowerSeries σ L} (hu : IsUnit u) :
    ∃ x : MvPowerSeries σ L, x^m =
      MvPowerSeries.expand m hm (MvPowerSeries.monomial n 1 * u) := by
  obtain ⟨v,hv⟩ := exists_unit_root hm hu
  refine ⟨MvPowerSeries.monomial n 1 * MvPowerSeries.expand m hm v,?_⟩
  rw [mul_pow,MvPowerSeries.monomial_pow,one_pow,← map_pow,hv,map_mul,
    MvPowerSeries.expand_monomial]

end Schinzel.Toric
