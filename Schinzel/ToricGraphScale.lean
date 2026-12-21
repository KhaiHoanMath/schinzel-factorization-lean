module

public import Schinzel.ToricSurfaceMap
public import Schinzel.ToricMonicPull
public import Schinzel.CorePower

@[expose] public section

/-!
# Stability of graph hypotheses under homotheties

A homothety multiplies each exponent by the same positive integer.
On the graph its effect is the power substitution on the parameter.
-/

namespace Schinzel.Toric
open Polynomial Matrix

variable {K : Type*} [Field K] {q : Polynomial (Laurent K 2)} {j B : ℕ}

theorem ordered_scalar (hj : 0 < j) (ho : Ordered (branch q)) :
    Ordered (branch (q.map (pull (scale 2 j)))) := by
  rw [branch_pull _ (scale_det _ hj.ne')]
  apply ho.chart (U := scale 2 j)
  intro i k
  by_cases h : i = k <;> simp [scale,h]

theorem branch_scalar_nonzero (hj : 0 < j) (hn : spec (slope B) (branch q) ≠ 0) :
    spec (slope B) (branch (q.map (pull (scale 2 j)))) ≠ 0 := by
  rw [branch_pull _ (scale_det _ hj.ne')]
  change spec (slope B) (chartPull (scale 2 j) (branch q)) ≠ 0
  rw [spec_chartPull,scale,smul_mulVec,one_mulVec,spec_smul]
  exact RankOne.power_ne_zero (Int.natCast_ne_zero.mpr hj.ne') hn

theorem split_scalar (hm : q.Monic) (hs : ¬ Irreducible (q.map (lineField (slope B))))
    (hj : 0 < j) :
    ¬ Irreducible ((q.map (pull (scale 2 j))).map (lineField (slope B))) :=
  fun hi => hs (irreducible_of_line_multiple hm hj
    (V := scale 2 j) (by rw [scale,smul_mulVec,one_mulVec]) hi)

end Schinzel.Toric
