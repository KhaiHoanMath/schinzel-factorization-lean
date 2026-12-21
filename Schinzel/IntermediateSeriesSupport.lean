module

public import Schinzel.IntermediateAbhyankar

@[expose] public section

/-!
# Coefficient comparison in the two local rings
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial
open scoped Matrix

variable {K L : Type*} [Field K] [Field L] (ι : K →+* L)

theorem cornerBase_coeff (F : Polynomial (K[X])) (i j : ℕ) :
    (cornerBase F).coeff ![(i : ℤ), (j : ℤ)] = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add _ _ hf hg =>
    simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hf,hg]
  | monomial s f =>
    induction f using Polynomial.induction_on' with
    | add _ _ hf hg =>
      simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hf,hg]
    | monomial r c =>
      rw [cornerBase_monomial,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,
        coeff_monomial]
      by_cases h : j = s <;> simp [h,eq_comm,coeff_monomial,Finsupp.single_apply]

def seriesIndex (i j : ℕ) : Option Unit →₀ ℕ := (Finsupp.single () i).optionElim j

theorem seriesIndex_eq (n : Option Unit →₀ ℕ) : seriesIndex (n (some ())) (n none) = n := by
  ext s
  cases s <;> simp [seriesIndex]

theorem localSeries_coeff_index (F : Polynomial (K[X])) (i j : ℕ) :
    MvPowerSeries.coeff (seriesIndex i j) (localSeries ι F) = ι ((F.coeff j).coeff i) := by
  have he : MvPowerSeries.optionEquivLeft Unit L (localSeries ι F) = formalSeries ι F :=
    DFunLike.congr_fun (localSeries_formal ι) F
  rw [seriesIndex,← MvPowerSeries.coeff_coeff_optionEquivLeft,he,
    PowerSeries.coeff_coeToMvPowerSeries]
  simp only [formalSeries,RingHom.comp_apply,coeToPowerSeries.ringHom_apply,
    coe_mapRingHom,coeff_coe,coeff_map]

theorem localSeries_coeff (F : Polynomial (K[X])) (n : Option Unit →₀ ℕ) :
    MvPowerSeries.coeff n (localSeries ι F) =
      ι ((cornerBase F).coeff ![(n (some ()):ℤ),(n none:ℤ)]) := by
  rw [cornerBase_coeff,← localSeries_coeff_index ι,seriesIndex_eq]

theorem localSeries_injective : Function.Injective (localSeries ι) := by
  intro F G h
  ext j i
  apply ι.injective
  rw [← localSeries_coeff_index ι,← localSeries_coeff_index ι,h]

end Schinzel.Toric
