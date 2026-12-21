module

public import Schinzel.IndexedDivisor
public import Schinzel.GridEquationCover
public import Schinzel.GridGainBounds

@[expose] public section

/-!
# The rows of the common grid

Restricting a cover minor removes indices from a row. It does not change
the row, the angular origin, or the choice of the branch logarithm.
-/

noncomputable section
namespace Schinzel.IndexedDivisor
open Polynomial NumberField Real Finset Grid
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
  {F G : Polynomial (K[X])} {H : K[X]} {B L n d N Q q : ℕ}
  {M C₀ : ℝ} {v : InfinitePlace K}
  (D : IndexedDivisor F G H B L n d M C₀ v)

def row (i : Fin n) : Finset (ZMod B) :=
  (D.T.attach.filter fun j => (D.label j).val.1 = i).image
    fun j => (D.label j).val.2

theorem label_mem (j : ↥D.T) : (D.label j).val.2 ∈ D.row (D.label j).val.1 :=
  mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩

theorem row_card : ∑ i, (D.row i).card = D.T.card := by
  have h (i : Fin n) : (D.row i).card =
      (D.T.attach.filter fun j => (D.label j).val.1 = i).card := by
    apply card_image_of_injOn
    intro a ha b hb he
    apply D.label.injective
    exact Subtype.ext (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he)
  simp_rw [h]
  simpa using (card_eq_sum_card_fiberwise
    (s := D.T.attach) (t := univ) (f := fun j => (D.label j).val.1)
    (fun _ _ => mem_univ _)).symm

theorem power [NeZero q] (j : ↥D.T) (a : ZMod q) :
    ((D.z j) ^ (B / q)) ^ a.val = sheetCharacter a (D.label j).val.2 *
      Complex.exp (branchExponent B a (D.g (D.patch (D.label j)) (D.label j).val.1)
        (D.t (D.label j))) := by
  rw [← D.agree j]
  exact (D.geometry.1.equation (D.label j)).cover_power a

variable {I : Finset (Fin d)} (h : I ⊆ D.T)

def index (a : ↥I) : ↥D.T := ⟨a, h a.property⟩

def column (a : ↥I) := (D.label (D.index h a)).val.2

def sheet (q : ℕ) (a : ↥I) : Fin n × ZMod q :=
  ((D.label (D.index h a)).val.1, (D.column h a).val)

theorem sheet_mem [NeZero q] (i : Fin n) (r : ZMod q) (a : ↥I)
    (ha : D.sheet h q a = (i,r)) : D.column h a ∈ gridSheet (D.row i) r := by
  obtain ⟨hi, hr⟩ := Prod.mk.inj ha
  rw [← hi]
  exact mem_filter.mpr ⟨D.label_mem _, hr⟩

theorem injOn_sheet (q : ℕ) (i : Fin n) (r : ZMod q) :
    Set.InjOn (D.column h) ↑(univ.filter fun a => D.sheet h q a = (i,r)) := by
  intro a ha b hb he
  have h' := congrArg Prod.fst ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hh : D.index h a = D.index h b :=
    D.label.injective (Subtype.ext (Prod.ext h' he))
  exact Subtype.ext (congrArg (fun z : ↥D.T => z.val) hh)

end Schinzel.IndexedDivisor
