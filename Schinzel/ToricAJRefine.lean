module

public import Schinzel.IntermediateIteratedExpansion
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-!
# Refinement of the ramification index

The substitution on the inner series is injective, hence extends to
the fraction field. The extension commutes with substitution in the
outer parameter. Thus a multiple of a splitting index is again a
splitting index, even in the iterated field.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial

variable {L : Type*} [Field L] {m n : ℕ}

def fracExpand (hm : m ≠ 0) :
    FractionRing (PowerSeries L) →+* FractionRing (PowerSeries L) :=
  IsFractionRing.lift (show Function.Injective
    ((algebraMap (PowerSeries L) (FractionRing (PowerSeries L))).comp
      (PowerSeries.expand m hm).toRingHom) from
      (IsFractionRing.injective _ _).comp (series_expand_injective hm))

theorem fracExpand_apply (hm : m ≠ 0) (p : PowerSeries L) :
    fracExpand (L := L) hm (algebraMap _ _ p) =
      algebraMap (PowerSeries L) _ (PowerSeries.expand m hm p) := by
  unfold fracExpand
  rw [IsFractionRing.lift_algebraMap]
  rfl

def ajMap (hm : m ≠ 0) :
    PowerSeries (PowerSeries L) →+* PowerSeries (FractionRing (PowerSeries L)) :=
  (PowerSeries.map (algebraMap (PowerSeries L) (FractionRing (PowerSeries L)))).comp
    ((outerExpansion hm).comp
      (PowerSeries.map (PowerSeries.expand m hm).toRingHom))

theorem ajMap_multiple (hm : m ≠ 0) (hn : n ≠ 0) :
    ajMap (L := L) (mul_ne_zero hn hm) =
      ((outerExpansion hn).comp (PowerSeries.map (fracExpand hn))).comp
        (ajMap hm) := by
  apply RingHom.ext
  intro p
  let i := algebraMap (PowerSeries L) (FractionRing (PowerSeries L))
  change PowerSeries.map i (PowerSeries.expand (n*m) _ _) = PowerSeries.expand n hn
    (PowerSeries.map (fracExpand hn) (PowerSeries.map i (PowerSeries.expand m hm _)))
  rw [PowerSeries.map_expand,PowerSeries.expand_mul n hn m hm,PowerSeries.map_expand,
    PowerSeries.map_expand]
  apply congrArg (PowerSeries.expand n hn)
  apply congrArg (PowerSeries.expand m hm)
  ext j
  rw [PowerSeries.coeff_map,PowerSeries.coeff_map,PowerSeries.coeff_map,PowerSeries.coeff_map,
    PowerSeries.coeff_map]
  change i (PowerSeries.expand (n*m) _ _) =
    fracExpand hn (i (PowerSeries.expand m hm _))
  rw [PowerSeries.expand_mul n hn m hm]
  exact (fracExpand_apply hn _).symm

theorem splits_refine (p : Polynomial (PowerSeries (PowerSeries L))) (hm : m ≠ 0)
    (hs : (p.map ((PowerSeries.map (algebraMap (PowerSeries L) (FractionRing (PowerSeries L)))).comp
      ((outerExpansion hm).comp
        (PowerSeries.map (PowerSeries.expand m hm).toRingHom)))).Splits)
    (hn : n ≠ 0) (hd : m ∣ n) :
    (p.map ((PowerSeries.map (algebraMap (PowerSeries L) (FractionRing (PowerSeries L)))).comp
      ((outerExpansion hn).comp
        (PowerSeries.map (PowerSeries.expand n hn).toRingHom)))).Splits := by
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm] at hk
  subst n
  have hk : k ≠ 0 := left_ne_zero_of_mul hn
  change (p.map (ajMap (mul_ne_zero hk hm))).Splits
  rw [ajMap_multiple hm hk,← Polynomial.map_map]
  exact hs.map _

end Schinzel.Toric
