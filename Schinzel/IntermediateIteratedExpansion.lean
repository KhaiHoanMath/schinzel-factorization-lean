module

public import Schinzel.IntermediateExpansionDescent
public import Schinzel.IntermediateVerticalTransfer

@[expose] public section

/-!
# Simultaneous expansion in iterated coordinates
-/

namespace Schinzel.Toric

variable {L : Type*} [Field L] {m : ℕ}

lemma seriesIndex_mul (m i j : ℕ) :
    seriesIndex (m*i) (m*j) = m • seriesIndex i j := by
  ext s
  cases s <;> simp [seriesIndex]

lemma iterated_coeff (f : MvPowerSeries (Option Unit) L) (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (MvPowerSeries.optionEquivLeft Unit L f)) =
      MvPowerSeries.coeff (seriesIndex i j) f := by
  rw [seriesIndex,← MvPowerSeries.coeff_coeff_optionEquivLeft]
  rfl

theorem iterated_expand (hm : m ≠ 0) (f : MvPowerSeries (Option Unit) L) :
    MvPowerSeries.optionEquivLeft Unit L (MvPowerSeries.expand m hm f) =
      PowerSeries.expand m hm (PowerSeries.map (PowerSeries.expand m hm).toRingHom
        (MvPowerSeries.optionEquivLeft Unit L f)) := by
  ext j i
  rw [iterated_coeff]
  by_cases hj : m ∣ j
  · obtain ⟨t,rfl⟩ := hj
    rw [PowerSeries.coeff_expand_mul,PowerSeries.coeff_map]
    change _ = PowerSeries.coeff i (PowerSeries.expand m hm _)
    by_cases hi : m ∣ i
    · obtain ⟨s,rfl⟩ := hi
      rw [PowerSeries.coeff_expand_mul,seriesIndex_mul,MvPowerSeries.coeff_expand_smul,
        iterated_coeff]
    rw [PowerSeries.coeff_expand_of_not_dvd m hm _ hi]
    apply MvPowerSeries.coeff_expand_of_not_dvd m hm f (i := some ())
    simpa [seriesIndex] using hi
  rw [PowerSeries.coeff_expand_of_not_dvd m hm _ hj,map_zero]
  apply MvPowerSeries.coeff_expand_of_not_dvd m hm f (i := none)
  simpa [seriesIndex] using hj

open Polynomial

/-- The usual simultaneous power substitution statement of the
Abhyankar–Jung theorem in two variables. -/
def ClassicalAJ (L : Type*) [Field L] : Prop :=
  ∀ p : Polynomial (MvPowerSeries (Option Unit) L), p.Monic →
    NormalCrossings p.discr → ∃ m : ℕ, ∃ hm : m ≠ 0,
      (p.map (MvPowerSeries.expand m hm).toRingHom).Splits

noncomputable def outerExpansion {R : Type*} [CommRing R] (hm : m ≠ 0) :
    PowerSeries R →+* PowerSeries R := (PowerSeries.expand m hm).toRingHom

theorem ClassicalAJ.iterated (h : ClassicalAJ L)
    (p : Polynomial (PowerSeries (PowerSeries L))) (hp : p.Monic)
    (ho : NormalCrossings
      (p.map (MvPowerSeries.optionEquivLeft Unit L).symm.toRingEquiv.toRingHom).discr) :
    ∃ m : ℕ, ∃ hm : m ≠ 0, ((p.map (PowerSeries.map (PowerSeries.expand m hm).toRingHom)).map
      (outerExpansion hm)).Splits := by
  let e := MvPowerSeries.optionEquivLeft Unit L
  obtain ⟨m,hm,hs⟩ := h _ (hp.map _) ho
  refine ⟨m,hm,?_⟩
  have ht := hs.map e.toRingEquiv.toRingHom
  rw [Polynomial.map_map,Polynomial.map_map] at ht
  rw [Polynomial.map_map]
  convert ht using 2
  apply RingHom.ext
  intro x
  change PowerSeries.expand m hm (PowerSeries.map (PowerSeries.expand m hm).toRingHom x) =
    MvPowerSeries.optionEquivLeft Unit L (MvPowerSeries.expand m hm (e.symm x))
  rw [iterated_expand,e.apply_symm_apply]

end Schinzel.Toric
