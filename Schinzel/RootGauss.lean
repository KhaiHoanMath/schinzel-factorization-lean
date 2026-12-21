module

public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Schinzel.FiniteGauss

@[expose] public section

/-!
# The Gauss norm of a split monic polynomial

The factors are indexed by a finite type, allowing repeated roots.
-/

namespace Schinzel

open Polynomial

/-- The Gauss norm at radius one is the product of the absolute values
of the roots outside the closed unit ball, counted with multiplicity. -/
theorem root_gauss_norm {K ι : Type*} [Field K] [Fintype ι]
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (z : ι → K) :
    (∏ i, (X - C (z i))).gaussNorm v 1 = ∏ i, max 1 (v (z i)) := by
  let G : K[X] →* ℝ := {
    toFun := fun f => f.gaussNorm v 1
    map_one' := by simpa only [map_one] using gaussNorm_C v 1 1
    map_mul' := gaussNorm_mul hv zero_lt_one }
  change G _ = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => gaussNorm_X_sub_C v (z i)

end Schinzel
