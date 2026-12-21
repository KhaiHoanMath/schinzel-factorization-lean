module

public import Schinzel.ToricNonmonic

@[expose] public section

/-!
# A transverse coordinate at a simple crossing

Let H(y,t) vanish simply in y at (x,0). First solve H(y,0)=u
over L[[u]], then lift to H(y,t)=u over L[[u]][[t]]. The image of
the first substitution contains the nonzero nonunit u, so the
substitution on K[y] is injective.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial

variable {K L : Type*} [Field K] [Field L]

theorem injective_of_parameter (φ : K[X] →+* PowerSeries L)
    {p : K[X]} (h : φ p = PowerSeries.X) : Function.Injective φ := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hn
  let I := RingHom.ker φ
  let _ : I.IsMaximal := (RingHom.ker_isPrime φ).isMaximal hn
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.lift I φ (fun _ ha => ha)
  have he : f (Ideal.Quotient.mk I p) = PowerSeries.X := h
  have hm : Ideal.Quotient.mk I p ≠ 0 := by
    intro hp
    rw [hp,map_zero] at he
    exact PowerSeries.X_ne_zero he.symm
  have hu := (isUnit_iff_ne_zero.mpr hm).map f
  rw [he,PowerSeries.isUnit_iff_constantCoeff,PowerSeries.constantCoeff_X] at hu
  exact not_isUnit_zero hu
private theorem swap_eval {S : Type*} [CommRing S] (φ : K →+* S) (y t : S)
    (H : Polynomial (K[X])) :
    ((Bivariate.swap H).map (eval₂RingHom φ t)).eval y =
      (eval₂RingHom (eval₂RingHom φ y) t) H := by
  have he : (eval₂RingHom (eval₂RingHom φ t) y).comp
      Bivariate.swap.toRingEquiv.toRingHom = eval₂RingHom (eval₂RingHom φ y) t := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun a => ?_) ?_) ?_
    all_goals simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom,AlgEquiv.coe_toRingEquiv,Bivariate.swap_X,
      Bivariate.swap_Y,Bivariate.swap_C_C,coe_eval₂RingHom,eval₂_X,eval₂_C]
  rw [eval_map]
  exact DFunLike.congr_fun he H

private theorem swap_at_zero {S : Type*} [CommRing S] (ι : K →+* S) (H : Polynomial (K[X])) :
    (Bivariate.swap H).map (eval₂RingHom ι 0) = (H.coeff 0).map ι := by
  have he : (mapRingHom (eval₂RingHom ι 0)).comp Bivariate.swap.toRingEquiv.toRingHom =
      (mapRingHom ι).comp (evalRingHom (0:K[X])) := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun a => ?_) ?_) ?_
    all_goals simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom,AlgEquiv.coe_toRingEquiv,Bivariate.swap_X,
      Bivariate.swap_Y,Bivariate.swap_C_C,coe_eval₂RingHom,eval₂_X,eval₂_C,
      coe_mapRingHom,coe_evalRingHom,eval_C,eval_X,map_C,map_X,map_zero]
  rw [coeff_zero_eq_eval_zero]
  exact DFunLike.congr_fun he H
private theorem reduce_parameter {R : Type*} [CommRing R] (ι : K →+* R) :
    PowerSeries.constantCoeff.comp
      (eval₂RingHom (PowerSeries.C.comp ι) PowerSeries.X) = eval₂RingHom ι 0 := by
  refine Polynomial.ringHom_ext (fun r => ?_) ?_
  · simp
  · simp

private theorem reduce_constants {R : Type*} [CommRing R] (ι : K →+* R) :
    PowerSeries.constantCoeff.comp (PowerSeries.C.comp ι) = ι := by
  ext x
  simp

theorem transverse_inverse (H : Polynomial (K[X])) (x : AlgebraicClosure K)
    (hx : aeval x (H.coeff 0) = 0) (hd : aeval x (H.coeff 0).derivative ≠ 0) :
    ∃ η : K[X] →+* PowerSeries (PowerSeries (AlgebraicClosure K)),
      Function.Injective (PowerSeries.constantCoeff.comp η) ∧
      (∀ p, aeval x p ≠ 0 ↔ IsUnit (η p)) ∧
      (eval₂RingHom η PowerSeries.X) H = PowerSeries.C PowerSeries.X := by
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap _ _
  let ρ := PowerSeries.C.comp ι
  let σ := PowerSeries.C.comp ρ
  let p := (H.coeff 0).map ρ - C PowerSeries.X
  have he : p.map PowerSeries.constantCoeff = (H.coeff 0).map ι := by
    unfold p
    rw [Polynomial.map_sub,Polynomial.map_map,
      show PowerSeries.constantCoeff.comp ρ = ι from reduce_constants _,map_C,
      PowerSeries.constantCoeff_X,C_0,sub_zero]
  have hf : (p.map PowerSeries.constantCoeff).IsRoot x := by
    rw [he,Polynomial.IsRoot.def,eval_map]
    exact hx
  have hf' : IsUnit ((p.map PowerSeries.constantCoeff).derivative.eval x) := by
    rw [he,derivative_map,eval_map,isUnit_iff_ne_zero]
    exact hd
  obtain ⟨y,hy,hy₀,hy'⟩ := liftSeriesRoot hf hf'
  let q := (Bivariate.swap H).map (eval₂RingHom σ PowerSeries.X) -
    C (PowerSeries.C PowerSeries.X)
  have hq : q.map PowerSeries.constantCoeff = p := by
    unfold q σ
    rw [Polynomial.map_sub,Polynomial.map_map,reduce_parameter,map_C,
      PowerSeries.constantCoeff_C,swap_at_zero]
  obtain ⟨z,hz,hz₀,_⟩ := liftSeriesRoot (p := q) (x := y)
    (by rw [hq]; exact hy) (by rw [hq]; exact hy')
  let η := eval₂RingHom σ z
  have hc : PowerSeries.constantCoeff.comp η = eval₂RingHom ρ y := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · simp [η,σ]
    · simp [η,hz₀]
  have hc' : PowerSeries.constantCoeff.comp (eval₂RingHom ρ y) = eval₂RingHom ι x := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · simp [ρ]
    · simp [hy₀]
  refine ⟨η,?_,?_,?_⟩
  · rw [hc]
    apply injective_of_parameter (p := H.coeff 0)
    rw [Polynomial.IsRoot.def] at hy
    unfold p at hy
    rw [eval_sub,eval_C,sub_eq_zero,eval_map] at hy
    exact hy
  · intro g
    rw [PowerSeries.isUnit_iff_constantCoeff,PowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero,← RingHom.comp_apply,← RingHom.comp_apply]
    rw [RingHom.comp_assoc,hc,hc']
    rfl
  · rw [Polynomial.IsRoot.def] at hz
    unfold q at hz
    rw [eval_sub,eval_C,sub_eq_zero,swap_eval] at hz
    exact hz

end Schinzel.Toric
