module

public import Schinzel.ToricMovingCoordinate
public import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section

/-!
# Transport of a moving coordinate through an integral extension

A longitudinal substitution is injective on the central fibre and
detects units at the specified point. These two properties survive
a ramification of the longitudinal parameter. After passing to the
fraction field, the resulting integral series supply the local
splitting required for descent.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial

universe u
variable {K : Type u} [Field K] {x : AlgebraicClosure K}
    {R S : Type*} [CommRing R] [CommRing S]
    {η : K[X] →+* PowerSeries R}

structure LocalCoordinate (x : AlgebraicClosure K)
    (η : K[X] →+* PowerSeries R) : Prop where
  injective : Function.Injective (PowerSeries.constantCoeff.comp η)
  units : ∀ p, aeval x p ≠ 0 ↔ IsUnit (η p)

theorem map_constant_series (f : R →+* S) (p : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.map f p) = f (PowerSeries.constantCoeff p) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]

theorem LocalCoordinate.map (h : LocalCoordinate x η) (f : R →+* S)
    (hi : Function.Injective f) (hu : ∀ a, IsUnit (f a) ↔ IsUnit a) :
    LocalCoordinate x ((PowerSeries.map f).comp η) := by
  constructor
  · intro p q he
    simp only [RingHom.comp_apply,map_constant_series] at he
    exact h.injective (hi he)
  · intro p
    rw [h.units,RingHom.comp_apply,PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.isUnit_iff_constantCoeff,map_constant_series,hu]

theorem map_eval_series (f : R →+* S) :
    (PowerSeries.map f).comp (eval₂RingHom η PowerSeries.X) =
      eval₂RingHom ((PowerSeries.map f).comp η) PowerSeries.X := by
  apply Polynomial.ringHom_ext
  · intro p
    simp
  · simp

theorem LocalCoordinate.map_split {P : Polynomial (Polynomial (K[X]))}
    (hs : (P.map (eval₂RingHom η PowerSeries.X)).Splits) (f : R →+* S) :
    (P.map (eval₂RingHom ((PowerSeries.map f).comp η) PowerSeries.X)).Splits := by
  rw [← map_eval_series,← map_map]
  exact hs.map _

theorem LocalCoordinate.expansion {L : Type*} [Field L]
    {ν : K[X] →+* PowerSeries (PowerSeries L)} (h : LocalCoordinate x ν)
    (m : ℕ) (hm : m ≠ 0) :
    LocalCoordinate x ((PowerSeries.map (PowerSeries.expand m hm).toRingHom).comp ν) := by
  apply h.map
  · intro p q hp
    ext j
    rw [← PowerSeries.coeff_expand_mul m hm p j,← PowerSeries.coeff_expand_mul m hm q j]
    exact congrArg (PowerSeries.coeff _) hp
  · intro p
    change IsUnit (PowerSeries.expand m hm p) ↔ IsUnit p
    rw [PowerSeries.isUnit_iff_constantCoeff,PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.constantCoeff_expand]

theorem LocalCoordinate.lift_split {A : Type u} [CommRing A] [IsDomain A]
    {ν : K[X] →+* PowerSeries A} (h : LocalCoordinate x ν)
    {P : Polynomial (Polynomial (K[X]))} (hm : P.Monic)
    (hs : (P.map (eval₂RingHom ν PowerSeries.X)).Splits) :
    ∃ (E : Type u) (_ : Field E) (T : Subring E)
      (ψ : PowerSeries (FractionRing K[X]) →+* PowerSeries E),
      MovingChart x T ψ ∧ (movingPoly P ψ).Splits ∧
      ∀ z, (movingPoly P ψ).IsRoot z → ∀ i, PowerSeries.coeff i z ∈ T := by
  let E := FractionRing A
  let g := algebraMap A E
  let e : A ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ he => IsFractionRing.injective A E (congrArg Subtype.val he),
      g.rangeRestrict_surjective⟩
  have hc := h.map e.toRingHom e.injective (fun a => by
    constructor
    · intro hu
      exact e.symm_apply_apply a ▸ hu.map e.symm
    · intro hu
      exact hu.map e)
  exact ⟨E,inferInstance,g.range,movingSplit_of_coordinate _ x _ hc.injective hc.units
    hm (LocalCoordinate.map_split hs e.toRingHom)⟩

end Schinzel.Toric
