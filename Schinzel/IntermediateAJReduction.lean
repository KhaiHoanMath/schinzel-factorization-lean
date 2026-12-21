module

public import Schinzel.IntermediateQuadratic
public import Schinzel.ToricPowerRoot
public import Schinzel.ToricUnramifiedCorner

@[expose] public section

/-!
# Only higher-degree ramified corners remain

The quadratic case follows by extracting a square root of a normal
crossing. In arbitrary degree the presence of any simple point in the
closed fibre already gives the required formal sheet.
-/

namespace Schinzel.Toric
open Polynomial

variable {K L : Type*} [Field K] [Field L] {σ : Type*}

theorem quadratic_crossings [IsAlgClosed L] [CharZero L]
    {p : Polynomial (MvPowerSeries σ L)} (hm : p.Monic) (hd : p.natDegree = 2)
    (ho : NormalCrossings p.discr) :
    ∃ f, (p.map (MvPowerSeries.expand 2 two_ne_zero).toRingHom).IsRoot f := by
  let _ : IsDomain (MvPowerSeries σ L) := NoZeroDivisors.to_isDomain _
  have hu : IsUnit (2 : MvPowerSeries σ L) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    rw [show (2:MvPowerSeries σ L) = 1+1 by ring,map_add,map_one,one_add_one_eq_two]
    exact two_ne_zero
  obtain ⟨n,u,hU,he⟩ := ho
  obtain ⟨x,hx⟩ := exists_crossing_root (show (2:ℕ) ≠ 0 from two_ne_zero) n hU
  rw [← he] at hx
  exact quadratic_sheet _ hu hm hd hx

theorem cornerFibre_local (ι : K →+* L) (P : Polynomial (Polynomial (K[X]))) :
    cornerFibre ι P = (P.map (localSeries ι)).map MvPowerSeries.constantCoeff := by
  ext i
  rw [cornerFibre_coeff,coeff_map,coeff_map,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    localSeries_coeff,cornerBase_coeff]
  rfl

theorem sheet_of_higher_local [CharZero L] [IsAlgClosed L] (ι : K →+* L)
    (h : HigherLocalAJ L) (P : Polynomial (Polynomial (K[X]))) (hm : P.Monic)
    (hd : 2 ≤ P.natDegree) (ho : Ordered (branch (P.map cornerBase)))
    (hn : branch (P.map cornerBase) ≠ 0) : HasRamifiedSheet ι P := by
  have hx := local_discr_crossings ι hm hd ho hn
  have hp := hm.map (localSeries ι)
  rcases hd.eq_or_lt with hd|hd
  · exact ⟨2,two_ne_zero,quadratic_crossings hp ((hm.natDegree_map _).trans hd.symm) hx⟩
  by_cases hs : ∃ a, (cornerFibre ι P).IsRoot a ∧ (cornerFibre ι P).derivative.eval a ≠ 0
  · obtain ⟨a,ha,ha'⟩ := hs
    exact hasRamifiedSheet_of_simple ι hm ha ha'
  push Not at hs
  rw [cornerFibre_local] at hs
  exact h _ hp (by rw [hm.natDegree_map]; exact hd) hx hs

theorem cornerRoots_of_higher [CharZero K] (h : HigherLocalAJ (AlgebraicClosure K)) :
    CornerRoots K :=
  cornerRoots_of_abhyankar (sheet_of_higher_local _ h)

end Schinzel.Toric
