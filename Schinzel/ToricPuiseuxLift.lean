module

public import Schinzel.ToricAJFull
public import Schinzel.ToricAJScaleCross
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section

/-!
# Embedding a finite extension after a power substitution

A primitive element has a monic minimal polynomial over the fraction
field. Clearing all denominators by one scaling of the variable gives
a monic integral equation, with nonzero discriminant by separability.
A root after a power substitution gives the desired embedding.
-/

namespace Schinzel.Toric
open Polynomial IntermediateField

private theorem lift_primitive {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a : E} (ha : IsIntegral F a) (hgen : F⟮a⟯ = ⊤) (e : F →+* F)
    {x : F} (hx : (minpoly F a).eval₂ e x = 0) :
    ∃ φ : E →+* F, ∀ y, φ (algebraMap F E y) = e y := by
  let u : AdjoinRoot (minpoly F a) ≃ₐ[F] E :=
    (adjoinRootEquivAdjoin F ha).trans ((equivOfEq hgen).trans topEquiv)
  refine ⟨(AdjoinRoot.lift e x hx).comp u.symm.toRingEquiv.toRingHom,fun y => ?_⟩
  change AdjoinRoot.lift e x hx (u.symm (algebraMap F E y)) = _
  rw [u.symm.commutes]
  exact AdjoinRoot.lift_of hx

private theorem clear_minimal {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
    (p : F[X]) (hp : p.Monic) (hi : Irreducible p) :
    ∃ (q : R[X]) (s : F), s ≠ 0 ∧ q.Monic ∧ 0 < q.natDegree ∧ q.discr ≠ 0 ∧
      q.map (algebraMap R F) = p.scaleRoots s := by
  let c := IsLocalization.commonDenom (nonZeroDivisors R) p.support p.coeff
  let s : F := algebraMap R F c
  have hs : s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp c.property)
  have hl : p.scaleRoots s ∈ lifts (algebraMap R F) :=
    IsLocalization.scaleRoots_commonDenom_mem_lifts (nonZeroDivisors R) p
      (by rw [hp.leadingCoeff]; exact one_mem _)
  obtain ⟨q,hq,hdeg,hm⟩ := lifts_and_natDegree_eq_and_monic hl ((monic_scaleRoots_iff s).mpr hp)
  have hd := hi.natDegree_pos
  refine ⟨q,s,hs,hm,by rw [hdeg,natDegree_scaleRoots]; exact hd,?_,hq⟩
  have hres := resultant_ne_zero p p.derivative hi.separable
  rw [natDegree_derivative,resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)] at hres
  have hn : (p.scaleRoots s).discr ≠ 0 := by
    rw [monic_discr_scaleRoots hp hd]
    exact mul_ne_zero (pow_ne_zero _ hs) (right_ne_zero_of_mul hres)
  rw [← hq,monic_discr_map hm] at hn
  exact fun h => hn (by rw [h,map_zero])

private theorem lift_scaled_root {R F E : Type*} [CommRing R] [Nontrivial R] [Field F]
    [Algebra R F] [IsFractionRing R F] [Field E] [Algebra F E]
    {a : E} (ha : IsIntegral F a) (hgen : F⟮a⟯ = ⊤)
    {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree) {s : F} (hs : s ≠ 0)
    (he : q.map (algebraMap R F) = (minpoly F a).scaleRoots s)
    (b : R →+* R) (hb : Function.Injective b) (hspl : (q.map b).Splits) :
    ∃ φ : E →+* F, ∀ t : R, φ (algebraMap F E (algebraMap R F t)) = algebraMap R F (b t) := by
  let i := algebraMap R F
  let j := i.comp b
  have hj : Function.Injective j := (IsFractionRing.injective _ _).comp hb
  let e : F →+* F := IsFractionRing.lift hj
  have hcomp : e.comp i = j := RingHom.ext (IsFractionRing.lift_algebraMap hj)
  obtain ⟨x,hx⟩ := hspl.exists_eval_eq_zero
    (natDegree_pos_iff_degree_pos.mp (by rw [hq.natDegree_map]; exact hd)).ne'
  have hx' := Polynomial.IsRoot.map i (show (q.map b).IsRoot x from hx)
  rw [Polynomial.map_map,show i.comp b = e.comp i from hcomp.symm,← Polynomial.map_map] at hx'
  change q.map i = _ at he
  rw [he,Polynomial.IsRoot.def,eval_map] at hx'
  have hroot := scaleRoots_eval₂_eq_zero (s := s⁻¹) e hx'
  rw [← scaleRoots_mul,mul_inv_cancel₀ hs,scaleRoots_one] at hroot
  obtain ⟨φ,hφ⟩ := lift_primitive ha hgen e hroot
  exact ⟨φ,fun t => (hφ _).trans (DFunLike.congr_fun hcomp t)⟩

variable {L : Type*} [Field L] [CharZero L]

theorem puiseux_embed_of_split (E : Type*) [Field E]
    [Algebra (FractionRing (PowerSeries L)) E] [FiniteDimensional (FractionRing (PowerSeries L)) E]
    (hs : ∀ p : Polynomial (PowerSeries L), p.Monic → p.discr ≠ 0 → ∃ m : ℕ, ∃ hm : m ≠ 0,
      (p.map (PowerSeries.expand m hm).toRingHom).Splits) :
    ∃ m : ℕ, ∃ hm : m ≠ 0, ∃ φ : E →+* FractionRing (PowerSeries L),
      ∀ t : PowerSeries L, φ (algebraMap (FractionRing (PowerSeries L)) E
        (algebraMap _ (FractionRing (PowerSeries L)) t)) =
        algebraMap _ (FractionRing (PowerSeries L)) (PowerSeries.expand m hm t) := by
  let F := FractionRing (PowerSeries L)
  let i := algebraMap (PowerSeries L) F
  have hi : Function.Injective i := IsFractionRing.injective _ _
  let _ : CharZero (PowerSeries L) := charZero_of_injective_ringHom
    (R := L) PowerSeries.C_injective
  let _ : CharZero F := charZero_of_injective_ringHom hi
  obtain ⟨a,ha⟩ := Field.exists_primitive_element F E
  have ha' : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  obtain ⟨q,s,hs',hq,hd,hn,he⟩ := clear_minimal (R := PowerSeries L) (minpoly F a)
    (minpoly.monic ha') (minpoly.irreducible ha')
  obtain ⟨m,hm,hspl⟩ := hs q hq hn
  exact ⟨m,hm,lift_scaled_root ha' ha hq hd hs' he _ (series_expand_injective hm) hspl⟩

end Schinzel.Toric
