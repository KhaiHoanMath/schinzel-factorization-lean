module

public import Schinzel.IntermediateUnramified

@[expose] public section

/-!
# Removing an unnecessary power substitution

A root on a ramified cover and each of its rotations have the same
constant term. When the resultant is nonzero there, the roots coincide.
A primitive rotation then forces all remaining exponents to be
multiples of the covering degree.
-/

namespace Schinzel.Toric
open Polynomial

variable {R : Type*} [CommRing R] {m : ℕ} {ζ : R}

lemma series_expand_injective (hm : m ≠ 0) :
    Function.Injective (PowerSeries.expand (R := R) m hm).toRingHom := by
  intro f g h
  change PowerSeries.expand m hm f = PowerSeries.expand m hm g at h
  ext n
  rw [← PowerSeries.coeff_expand_mul m hm f n,h,PowerSeries.coeff_expand_mul]

lemma rotate_expand (hm : m ≠ 0) (hζ : IsPrimitiveRoot ζ m) :
    (PowerSeries.rescale ζ).comp (PowerSeries.expand m hm).toRingHom =
      (PowerSeries.expand m hm).toRingHom := by
  ext f n
  change PowerSeries.coeff n (PowerSeries.rescale ζ (PowerSeries.expand m hm f)) =
    PowerSeries.coeff n (PowerSeries.expand m hm f)
  rw [PowerSeries.coeff_rescale]
  by_cases h : m ∣ n
  · obtain ⟨k,rfl⟩ := h
    rw [pow_mul,hζ.pow_eq_one,one_pow,one_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm _ h,mul_zero]

variable [IsDomain R]

lemma range_expand_of_fixed (hm : m ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    {x : PowerSeries R} (hx : PowerSeries.rescale ζ x = x) :
    x ∈ (PowerSeries.expand m hm).toRingHom.range := by
  refine ⟨PowerSeries.mk (fun i => PowerSeries.coeff (m*i) x),?_⟩
  change PowerSeries.expand m hm _ = _
  ext n
  by_cases h : m ∣ n
  · obtain ⟨k,rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul,PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_expand_of_not_dvd m hm _ h]
  by_contra hn
  have hr := congrArg (PowerSeries.coeff n) hx
  rw [PowerSeries.coeff_rescale] at hr
  exact h (hζ.dvd_of_pow_eq_one _ (mul_right_cancel₀ (Ne.symm hn)
    (hr.trans (one_mul _).symm)))

theorem transverse_descent (hm : m ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    {p : Polynomial (PowerSeries R)} (hp : p.Monic)
    (hr : PowerSeries.constantCoeff (p.resultant p.derivative) ≠ 0)
    (hs : (p.map (PowerSeries.expand m hm).toRingHom).Splits) : p.Splits := by
  let e : PowerSeries R →+* PowerSeries R := (PowerSeries.expand m hm).toRingHom
  have he := series_expand_injective (R := R) hm
  apply hs.of_splits_map_of_injective he
  intro x hx
  have hx' := isRoot_of_mem_roots hx
  apply range_expand_of_fixed hm hζ
  refine root_eq_of_residue PowerSeries.constantCoeff (hp.map e) ?_ ?_ hx' ?_
  · rw [derivative_map,natDegree_map_eq_of_injective he,natDegree_map_eq_of_injective he,
      resultant_map_map]
    exact (PowerSeries.constantCoeff_expand m hm _).trans_ne hr
  · have ht : ((p.map e).map (PowerSeries.rescale ζ)).IsRoot (PowerSeries.rescale ζ x) := by
      rw [IsRoot.def,eval_map_apply,show (p.map e).eval x = 0 from hx',map_zero]
    rw [Polynomial.map_map,rotate_expand hm hζ] at ht
    exact ht
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_rescale,pow_zero,one_mul]

end Schinzel.Toric
