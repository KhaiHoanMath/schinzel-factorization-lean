module

public import Schinzel.IntermediateDiscrFactor

@[expose] public section

/-!
# Simple roots of the special fibre of a formal factor
-/

namespace Schinzel.Toric
open Polynomial

variable {L : Type*} [Field L] {p : Polynomial (MvPowerSeries (Option Unit) L)}

lemma formal_factor_root (hm : p.Monic) {a : L}
    (ha : (p.map MvPowerSeries.constantCoeff).IsRoot a)
    (hu : (p.map MvPowerSeries.constantCoeff).derivative.eval a ≠ 0) :
    ∃ y, p.IsRoot y := by
  let e := MvPowerSeries.optionEquivLeft Unit L
  let q := p.map e.toRingEquiv.toRingHom
  have he : ((q.map PowerSeries.constantCoeff).map PowerSeries.constantCoeff) =
      p.map MvPowerSeries.constantCoeff := by
    ext i
    rw [coeff_map,coeff_map,coeff_map,coeff_map]
    change PowerSeries.constantCoeff (PowerSeries.constantCoeff
      (MvPowerSeries.optionEquivLeft Unit L (p.coeff i))) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_coeToMvPowerSeries,MvPowerSeries.coeff_coeff_optionEquivLeft,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [show (Finsupp.single () 0).optionElim 0 = (0 : Option Unit →₀ ℕ) from
      seriesIndex_eq 0]
  rw [← he] at ha hu
  have hq : q.Monic := hm.map _
  obtain ⟨x,hx,_,hx'⟩ := simpleSeriesLift (hq.map PowerSeries.constantCoeff) ha
    (isUnit_iff_ne_zero.mpr hu)
  obtain ⟨y,hy,_⟩ := simpleSeriesLift hq hx hx'
  refine ⟨e.symm y,?_⟩
  rw [Polynomial.IsRoot.def]
  have hi : Function.Injective e.toRingEquiv.toRingHom := e.injective
  apply hi
  rw [← eval_map_apply,map_zero,show e.toRingEquiv.toRingHom (e.symm y) = y from
    e.apply_symm_apply y]
  exact hy

def SeriesRoot (p : Polynomial (MvPowerSeries (Option Unit) L)) : Prop :=
  ∃ m : ℕ, ∃ hm : m ≠ 0, ∃ f, (p.map (MvPowerSeries.expand m hm).toRingHom).IsRoot f

theorem seriesRoot_of_root {f} (hf : p.IsRoot f) : SeriesRoot p := by
  refine ⟨1,one_ne_zero,f,?_⟩
  have hid : (MvPowerSeries.expand (σ := Option Unit) (R := L) 1 one_ne_zero).toRingHom =
      RingHom.id _ := RingHom.ext fun x => MvPowerSeries.expand_one_apply x
  rwa [hid,Polynomial.map_id]

end Schinzel.Toric
