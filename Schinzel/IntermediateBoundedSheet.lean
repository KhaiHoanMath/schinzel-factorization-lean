module

public import Schinzel.IntermediateSeriesPower

@[expose] public section

/-!
# From a ramified local branch to the auxiliary polynomial

No simultaneous splitting is needed. It suffices to find a single
formal branch after an unspecified common power substitution.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial

variable {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    {P : Polynomial (Polynomial (K[X]))}

def HasRamifiedSheet (P : Polynomial (Polynomial (K[X]))) : Prop :=
  ∃ m : ℕ, ∃ hm : m ≠ 0, ∃ f,
    ((P.map (localSeries ι)).map (MvPowerSeries.expand m hm).toRingHom).IsRoot f

theorem exists_small_formal_root [CharZero L] [IsAlgClosed L]
    (hP : P.Monic) (h : HasRamifiedSheet ι P) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ P.natDegree ∧ ∃ x,
      ((P.map (cornerPower j)).map (formalSeries ι)).IsRoot x := by
  obtain ⟨m,hm,hf⟩ := h
  obtain ⟨j,hj,hd,g,hg⟩ := exists_small_expansion _ (hP.map _).ne_zero hm hf
  rw [Polynomial.map_map,localSeries_expand,← Polynomial.map_map] at hg
  refine ⟨j,Nat.one_le_iff_ne_zero.mpr hj,hd.trans natDegree_map_le,?_⟩
  rw [← localSeries_formal ι,← Polynomial.map_map]
  let e := (MvPowerSeries.optionEquivLeft Unit L).toRingEquiv.toRingHom
  refine ⟨e g,?_⟩
  change (((P.map (cornerPower j)).map (localSeries ι)).map e).eval (e g) = 0
  rw [eval_map_apply,show ((P.map (cornerPower j)).map (localSeries ι)).eval g = 0 from hg,map_zero]

end Schinzel.Toric
