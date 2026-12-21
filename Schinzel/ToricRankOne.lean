module

public import Schinzel.ToricMonoDim

@[expose] public section

/-!
# Base of induction for monic equations

A nonzero weight is itself a nonsingular one-dimensional isogeny.
The two models for its function field agree after adjoining inverses.
-/

namespace Schinzel.Toric

open Polynomial

private theorem reverse_inner (K : Type*) [Field K] :
    ∃ ψ : FractionRing K[X] →+* FractionRing (Laurent K 1),
      ψ.comp innerFraction = algebraMap _ _ := by
  let g := (algebraMap (Laurent K 1) (FractionRing (Laurent K 1))).comp (coverCoefficient (K := K))
  have hg : Function.Injective g :=
    (IsFractionRing.injective _ _).comp coverCoefficient_injective
  let ψ : FractionRing K[X] →+* FractionRing (Laurent K 1) := IsFractionRing.lift hg
  let i := (RankOne.collapse (K := K)).symm.toRingHom
  have he : ψ.comp (innerFraction.comp i) =
      (algebraMap _ (FractionRing (Laurent K 1))).comp i := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent]
    change ψ (innerFraction (coverCoefficient x)) = g x
    rw [innerFraction_coverCoefficient]
    exact IsFractionRing.lift_algebraMap hg _
  refine ⟨ψ,RingHom.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := RankOne.collapse.symm.surjective x
  exact DFunLike.congr_fun he x

theorem monoDim_one (K : Type*) [Field K] : MonoDim K 1 1 := by
  intro D hD p hm _ _ _ hp r hr
  have hdet : (lineMatrix r).det ≠ 0 := by
    have hx := hr (fun _ => 1) (by intro e; exact one_ne_zero (congrFun e 0))
      (by intro i; simp; omega)
    simpa [Matrix.det_fin_one,lineMatrix,dotProduct] using hx
  obtain ⟨ψ,hψ⟩ := reverse_inner K
  rw [lineField,← Polynomial.map_map]
  apply ((hm.map _).map _).irreducible_of_irreducible_map ψ _
  rw [Polynomial.map_map,hψ]
  exact (hp.pull hm hdet).generic

end Schinzel.Toric
