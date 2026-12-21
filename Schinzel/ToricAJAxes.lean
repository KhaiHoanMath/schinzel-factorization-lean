module

public import Schinzel.IntermediateIteratedExpansion
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

/-!
# The two expansions of a formal germ

The first expansion has the variable indexed by `none` on the outside.
Interchanging the coordinates puts it on the inside. In both cases we
embed the inner coefficient ring in its fraction field.
-/

noncomputable section
namespace Schinzel.Toric.Axes
open MvPowerSeries
variable {L : Type*} [Field L]

abbrev Germ (L : Type*) := MvPowerSeries (Option Unit) L
abbrev Iter (L : Type*) := PowerSeries (PowerSeries L)
abbrev Local (L : Type*) [Field L] := PowerSeries (FractionRing (PowerSeries L))

def first (L : Type*) [Field L] : Germ L ≃+* Iter L :=
  (optionEquivLeft Unit L).toRingEquiv

def second (L : Type*) [Field L] : Germ L ≃+* Iter L :=
  (renameEquiv L (Equiv.swap none (some ()))).toRingEquiv.trans (first L)

theorem first_coeff (f : Germ L) (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (first L f)) =
      coeff (seriesIndex i j) f := iterated_coeff f i j

theorem second_coeff (f : Germ L) (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (second L f)) =
      coeff (seriesIndex j i) f := by
  let e := (Equiv.swap none (some ())).toEmbedding
  change PowerSeries.coeff i (PowerSeries.coeff j (first L (rename e f))) = _
  rw [first_coeff,← coeff_embDomain_rename e f (seriesIndex j i)]
  apply congrArg (fun n => coeff n (rename e f))
  ext s
  obtain ⟨a,rfl⟩ := (Equiv.swap none (some ())).surjective s
  change seriesIndex i j (e a) = (Finsupp.embDomain e (seriesIndex j i)) (e a)
  rw [Finsupp.embDomain_apply_self]
  cases a <;> simp [e,seriesIndex]

def ι (L : Type*) [Field L] : PowerSeries L →+* FractionRing (PowerSeries L) :=
  algebraMap _ _

def along (e : Germ L ≃+* Iter L) : Germ L →+* Local L :=
  (PowerSeries.map (ι L)).comp e.toRingHom

lemma along_inj (e : Germ L ≃+* Iter L) : Function.Injective (along e) :=
  (PowerSeries.map_injective (ι L) (IsFractionRing.injective _ (FractionRing (PowerSeries L)))).comp e.injective

lemma along_constant (e : Germ L ≃+* Iter L) (f : Germ L) :
    ∃ t : PowerSeries L, PowerSeries.constantCoeff (along e f) = ι L t := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact ⟨_,PowerSeries.coeff_map (ι L) 0 (e f)⟩

lemma along_range (e : Germ L ≃+* Iter L) (f : Local L)
    (h : ∀ n, ∃ t, PowerSeries.coeff n f = ι L t) : ∃ x, along e x = f := by
  choose t ht using h
  obtain ⟨x,hx⟩ := e.surjective (PowerSeries.mk t)
  refine ⟨x,?_⟩
  change PowerSeries.map (ι L) (e x) = f
  ext i
  rw [PowerSeries.coeff_map,hx,PowerSeries.coeff_mk,ht]

end Schinzel.Toric.Axes
