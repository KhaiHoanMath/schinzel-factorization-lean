module

public import Schinzel.ToricVerticalEnds

@[expose] public section

/-!
# Transfer of the longitudinal normal crossing to iterated power series

Base change on coefficients commutes with the corner map. The exponent
in the transverse variable is zero, so the resulting power is taken in
the inner series ring.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial

variable {K L : Type*} [Field K] [Field L] (ι : K →+* L)

theorem localSeries_baseChange (D : Polynomial (K[X])) :
    MvPowerSeries.map ι (localSeries (RingHom.id K) D) = localSeries ι D := by
  ext n
  rw [MvPowerSeries.coeff_map,localSeries_coeff,localSeries_coeff,RingHom.id_apply]

theorem formalSeries_injective : Function.Injective (formalSeries ι) := by
  rw [← localSeries_formal ι]
  exact (MvPowerSeries.optionEquivLeft Unit L).injective.comp (localSeries_injective ι)

theorem seriesIndex_zero (a : ℕ) :
    seriesIndex a 0 = Finsupp.single (some ()) a := by
  ext s
  cases s <;> simp [seriesIndex]

theorem vertical_monomial (a : ℕ) :
    MvPowerSeries.optionEquivLeft Unit L (MvPowerSeries.monomial (seriesIndex a 0) 1) =
      PowerSeries.C (PowerSeries.X^a) := by
  rw [seriesIndex_zero,← MvPowerSeries.X_pow_eq,map_pow,
    MvPowerSeries.optionEquivLeft_X_some,map_pow]
  rfl

theorem vertical_transfer (P : Polynomial (Polynomial (K[X])))
    (hz : ∃ a u, IsUnit u ∧ localSeries (RingHom.id K) (P.resultant P.derivative) =
      MvPowerSeries.monomial (seriesIndex a 0) 1 * u) :
    let p := P.map (formalSeries ι)
    ∃ a u, IsUnit u ∧ p.resultant p.derivative = PowerSeries.C (PowerSeries.X^a) * u := by
  obtain ⟨a,u,hu,he⟩ := hz
  refine ⟨a,_,(hu.map (MvPowerSeries.map ι)).map (MvPowerSeries.optionEquivLeft Unit L),?_⟩
  rw [derivative_map,natDegree_map_eq_of_injective (formalSeries_injective ι),
    natDegree_map_eq_of_injective (formalSeries_injective ι),resultant_map_map]
  have ht : MvPowerSeries.optionEquivLeft Unit L
      (localSeries ι (P.resultant P.derivative)) = formalSeries ι (P.resultant P.derivative) :=
    DFunLike.congr_fun (localSeries_formal ι) _
  rw [← ht,← localSeries_baseChange,he,map_mul,MvPowerSeries.map_monomial,map_one,
    map_mul,vertical_monomial]

end Schinzel.Toric
