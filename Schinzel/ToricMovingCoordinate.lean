module

public import Schinzel.ToricMovingSplit

@[expose] public section

/-!
# Extending a local change of coordinate

An integral local substitution in the polynomial parameter extends
uniquely on rational functions, provided the reduced substitution
remains injective. Evaluating series at t then supplies a moving chart
on the completed field of coefficients.
-/

namespace Schinzel.Toric
open Polynomial

variable {M E K : Type*} [Field M] [Field E] [Field K]

open PowerSeries WithPiTopology in
private theorem extend_power (ξ : M →+* PowerSeries E) :
    ∃ ψ : PowerSeries M →+* PowerSeries E,
      ψ PowerSeries.X = PowerSeries.X ∧ ∀ r, ψ (PowerSeries.C r) = ξ r := by
  let _ : UniformSpace M := ⊥
  let _ : UniformSpace E := ⊥
  let _ : DiscreteTopology M := ⟨rfl⟩
  let _ : DiscreteTopology E := ⟨rfl⟩
  have hξ : Continuous ξ := continuous_of_discreteTopology
  refine ⟨PowerSeries.eval₂Hom hξ HasEval.X,?_,?_⟩
  · rw [coe_eval₂Hom,PowerSeries.eval₂_X]
  · intro r
    rw [coe_eval₂Hom,PowerSeries.eval₂_C]

theorem movingChart_of_coordinate (R : Subring E)
    (x : AlgebraicClosure K) (η : K[X] →+* PowerSeries R)
    (hi : Function.Injective (PowerSeries.constantCoeff.comp η))
    (hu : ∀ p, aeval x p ≠ 0 ↔ IsUnit (η p)) :
    ∃ ψ : PowerSeries (FractionRing K[X]) →+* PowerSeries E, MovingChart x R ψ ∧
      ∀ P, movingPoly P ψ =
        P.map (eval₂RingHom ((PowerSeries.map R.subtype).comp η) PowerSeries.X) := by
  let f := (PowerSeries.map R.subtype).comp η
  have hf : ∀ p : nonZeroDivisors K[X], IsUnit (f p) := by
    intro p
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    change PowerSeries.constantCoeff (PowerSeries.map R.subtype (η p)) ≠ 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff]
    exact (map_ne_zero_iff _ R.subtype_injective).mpr
      ((map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero p.property))
  let ξ : FractionRing K[X] →+* PowerSeries E := IsLocalization.lift hf
  obtain ⟨ψ,hψ,hc⟩ := extend_power ξ
  have he (p : K[X]) : ψ (PowerSeries.C (algebraMap K[X] _ p)) = f p := by
    rw [hc]
    exact IsLocalization.lift_eq hf p
  refine ⟨ψ,⟨hψ,fun p => ⟨η p,(he p).symm,hu p⟩⟩,?_⟩
  intro P
  rw [movingPoly,graphPoly,map_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro p
    simp only [RingHom.comp_apply,coeToPowerSeries.ringHom_apply,coe_mapRingHom,map_C,
      RingHom.id_apply,coe_C,he]
    change f p = eval₂ f PowerSeries.X (C p)
    rw [eval₂_C]
  · simp [hψ]

/-- A splitting directly over the integral ring in the moving coordinates
suffices. No control of factors over the rational function field is needed. -/
theorem movingSplit_of_coordinate (R : Subring E)
    (x : AlgebraicClosure K) (η : K[X] →+* PowerSeries R)
    (hi : Function.Injective (PowerSeries.constantCoeff.comp η))
    (hu : ∀ p, aeval x p ≠ 0 ↔ IsUnit (η p))
    {P : Polynomial (Polynomial (K[X]))} (hm : P.Monic)
    (hs : (P.map (eval₂RingHom η PowerSeries.X)).Splits) :
    ∃ ψ : PowerSeries (FractionRing K[X]) →+* PowerSeries E,
      MovingChart x R ψ ∧ (movingPoly P ψ).Splits ∧
      ∀ z, (movingPoly P ψ).IsRoot z → ∀ i, PowerSeries.coeff i z ∈ R := by
  obtain ⟨ψ,hψ,he⟩ := movingChart_of_coordinate R x η hi hu
  let f := PowerSeries.map R.subtype
  have heq : movingPoly P ψ = (P.map (eval₂RingHom η PowerSeries.X)).map f := by
    rw [he,map_map]
    congr 1
    apply Polynomial.ringHom_ext
    · intro p
      simp [f]
    · simp [f]
  refine ⟨ψ,hψ,?_⟩
  rw [heq]
  refine ⟨hs.map _,?_⟩
  intro z hz i
  have hn := ((hm.map (eval₂RingHom η PowerSeries.X)).map f).ne_zero
  have hr := (mem_roots hn).mpr hz
  rw [hs.roots_map_of_ne_zero hn,Multiset.mem_map] at hr
  obtain ⟨y,_,rfl⟩ := hr
  rw [show f = PowerSeries.map R.subtype from rfl,PowerSeries.coeff_map]
  exact (PowerSeries.coeff i y).property

end Schinzel.Toric
