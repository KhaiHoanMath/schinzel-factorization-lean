module

public import Schinzel.ToricCornerRoot
public import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section

/-!
# The ramified parameter on the longitudinal line

After y = r^m a polynomial in y can be recovered by reading every
m-th coefficient. The substitution preserves the constant coefficient,
so it also detects units at the origin.
-/

noncomputable section
namespace Schinzel.Toric

open Polynomial

variable {K L : Type*} [Field K] [Field L] (ι : K →+* L) {m : ℕ} (hm : m ≠ 0)

def parameter (ι : K →+* L) {m : ℕ} (hm : m ≠ 0) : K[X] →+* PowerSeries L :=
  (PowerSeries.expand m hm).toRingHom.comp
    (coeToPowerSeries.ringHom.comp (mapRingHom ι))

theorem parameter_apply (p : K[X]) :
    parameter ι hm p = PowerSeries.expand m hm (↑(p.map ι) : PowerSeries L) := rfl

theorem parameter_X : parameter ι hm X = PowerSeries.X ^ m := by
  rw [parameter_apply,map_X,coe_X,PowerSeries.expand_X]

theorem parameter_C (x : K) : parameter ι hm (C x) = PowerSeries.C (ι x) := by
  rw [parameter_apply,map_C,coe_C,PowerSeries.expand_C]

theorem parameter_coeff (p : K[X]) (i : ℕ) :
    PowerSeries.coeff (m*i) (parameter ι hm p) = ι (p.coeff i) := by
  rw [parameter_apply,PowerSeries.coeff_expand_mul,coeff_coe,coeff_map]

theorem parameter_injective : Function.Injective (parameter ι hm) := by
  intro p q hpq
  ext i
  apply ι.injective
  rw [← parameter_coeff ι hm p,← parameter_coeff ι hm q,hpq]

theorem parameter_zero (p : K[X]) :
    PowerSeries.constantCoeff (parameter ι hm p) = ι (p.coeff 0) := by
  simpa only [mul_zero,PowerSeries.coeff_zero_eq_constantCoeff] using parameter_coeff ι hm p 0

theorem parameter_unit (p : K[X]) :
    IsUnit (parameter ι hm p) ↔ p.coeff 0 ≠ 0 := by
  rw [PowerSeries.isUnit_iff_constantCoeff,parameter_zero,isUnit_iff_ne_zero,
    map_ne_zero_iff _ ι.injective]

end Schinzel.Toric
