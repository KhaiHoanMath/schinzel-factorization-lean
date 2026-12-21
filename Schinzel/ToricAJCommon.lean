module

public import Schinzel.ToricAJAxes
public import Schinzel.ToricAJRefine
public import Schinzel.ToricAJFull

@[expose] public section

/-!
# A common ramification index for the two expansions
-/

namespace Schinzel.Toric.Axes

variable {L : Type*} [Field L] {m : ℕ}

theorem second_expand (hm : m ≠ 0) (f : MvPowerSeries (Option Unit) L) :
    second L (MvPowerSeries.expand m hm f) =
      PowerSeries.expand m hm (PowerSeries.map (PowerSeries.expand m hm).toRingHom
        (second L f)) := by
  ext j i
  rw [second_coeff]
  by_cases hj : m ∣ j
  · obtain ⟨t,rfl⟩ := hj
    rw [PowerSeries.coeff_expand_mul,PowerSeries.coeff_map]
    change _ = PowerSeries.coeff i (PowerSeries.expand m hm _)
    by_cases hi : m ∣ i
    · obtain ⟨s,rfl⟩ := hi
      rw [PowerSeries.coeff_expand_mul,seriesIndex_mul,MvPowerSeries.coeff_expand_smul,
        second_coeff]
    rw [PowerSeries.coeff_expand_of_not_dvd m hm _ hi]
    apply MvPowerSeries.coeff_expand_of_not_dvd m hm f (i := none)
    simpa [seriesIndex] using hi
  rw [PowerSeries.coeff_expand_of_not_dvd m hm _ hj,map_zero]
  apply MvPowerSeries.coeff_expand_of_not_dvd m hm f (i := some ())
  simpa [seriesIndex] using hj

open Polynomial

theorem common_ramification
    (h : ∀ p : Polynomial (Iter L), p.Monic → p.discr ≠ 0 →
      ∃ m : ℕ, ∃ hm : m ≠ 0, (p.map (ajMap hm)).Splits)
    (p : Polynomial (Germ L)) (hp : p.Monic) (hn : p.discr ≠ 0) :
    ∃ m : ℕ, ∃ hm : m ≠ 0, let q := p.map (MvPowerSeries.expand m hm).toRingHom
      (q.map (along (first L))).Splits ∧ (q.map (along (second L))).Splits := by
  have aux (e : Germ L ≃+* Iter L) :
      ∃ m : ℕ, ∃ hm : m ≠ 0, ((p.map e.toRingHom).map (ajMap hm)).Splits := by
    apply h _ (hp.map _)
    rw [monic_discr_map hp]
    exact (map_ne_zero_iff _ e.injective).mpr hn
  obtain ⟨a,ha,h₁⟩ := aux (first L)
  obtain ⟨b,hb,h₂⟩ := aux (second L)
  have hm := mul_ne_zero ha hb
  have lift (e : Germ L ≃+* Iter L)
      (he : ∀ f : Germ L, e (MvPowerSeries.expand (a*b) hm f) =
        PowerSeries.expand (a*b) hm
          (PowerSeries.map (PowerSeries.expand (a*b) hm).toRingHom (e f)))
      (hs : ((p.map e.toRingHom).map (ajMap hm)).Splits) :
      ((p.map (MvPowerSeries.expand (a*b) hm).toRingHom).map (along e)).Splits := by
    rw [Polynomial.map_map] at hs ⊢
    have hc : (along e).comp (MvPowerSeries.expand (a*b) hm).toRingHom =
        (ajMap hm).comp e.toRingHom := by
      apply RingHom.ext
      intro f
      exact congrArg (PowerSeries.map (ι L)) (he f)
    rwa [hc]
  exact ⟨a*b,hm,lift (first L) (iterated_expand hm)
    (splits_refine _ ha h₁ hm (dvd_mul_right _ _)),
    lift (second L) (second_expand hm) (splits_refine _ hb h₂ hm (dvd_mul_left _ _))⟩

end Schinzel.Toric.Axes
