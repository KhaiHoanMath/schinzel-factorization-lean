module

public import Schinzel.IntermediatePuiseuxDegree
public import Schinzel.ToricCornerRoot
public import Mathlib.RingTheory.MvPowerSeries.Equiv

@[expose] public section

/-!
# A single branch with bounded ramification in the two-variable model

Both variables are raised to the same power. We work in the genuine
two-variable series ring for the action of roots of unity, and pass to
iterated series only after bounding the ramification of one branch.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial

variable {K L : Type*} [Field K] [Field L] (ι : K →+* L)

def cornerPower (j : ℕ) : Polynomial (K[X]) →+* Polynomial (K[X]) :=
  eval₂RingHom (C.comp (eval₂RingHom C (X^j))) (X^j)

lemma cornerPower_X (j : ℕ) : cornerPower (K := K) j X = X^j := eval₂_X _ _

lemma cornerPower_C_X (j : ℕ) : cornerPower (K := K) j (C X) = C (X^j) := by
  simp only [cornerPower,coe_eval₂RingHom,eval₂_C,RingHom.comp_apply,eval₂_X]

lemma cornerPower_C_C (j : ℕ) (x : K) : cornerPower j (C (C x)) = C (C x) := by
  simp only [cornerPower,coe_eval₂RingHom,eval₂_C,RingHom.comp_apply]

def localSeries : Polynomial (K[X]) →+* MvPowerSeries (Option Unit) L :=
  eval₂RingHom (eval₂RingHom (MvPowerSeries.C.comp ι) (MvPowerSeries.X (some ())))
    (MvPowerSeries.X none)

lemma localSeries_X : localSeries ι X = MvPowerSeries.X none := eval₂_X _ _

lemma localSeries_C_X : localSeries ι (C X) = MvPowerSeries.X (some ()) := by
  simp only [localSeries,coe_eval₂RingHom,eval₂_C,eval₂_X]

lemma localSeries_C_C (x : K) : localSeries ι (C (C x)) = MvPowerSeries.C (ι x) := by
  simp only [localSeries,coe_eval₂RingHom,eval₂_C,RingHom.comp_apply]

lemma localSeries_expand {j : ℕ} (hj : j ≠ 0) :
    (MvPowerSeries.expand j hj).toRingHom.comp (localSeries ι) =
      (localSeries ι).comp (cornerPower j) := by
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun x => ?_) ?_) ?_
  · simp only [RingHom.comp_apply,cornerPower_C_C,localSeries_C_C]
    exact MvPowerSeries.expand_C j hj _
  · simp only [RingHom.comp_apply,cornerPower_C_X,map_pow,localSeries_C_X]
    exact MvPowerSeries.expand_X j hj _
  · simp only [RingHom.comp_apply,cornerPower_X,map_pow,localSeries_X]
    exact MvPowerSeries.expand_X j hj _

lemma localSeries_formal :
    (MvPowerSeries.optionEquivLeft Unit L).toRingEquiv.toRingHom.comp (localSeries ι) =
      formalSeries ι := by
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun x => ?_) ?_) ?_
  · simp only [RingHom.comp_apply,localSeries_C_C,formalSeries_C_C]
    exact MvPowerSeries.optionEquivLeft_C _
  · simp only [RingHom.comp_apply,localSeries_C_X,formalSeries_C_X]
    exact MvPowerSeries.optionEquivLeft_X_some _
  · simp only [RingHom.comp_apply,localSeries_X,formalSeries_X]
    exact MvPowerSeries.optionEquivLeft_X_none

end Schinzel.Toric
