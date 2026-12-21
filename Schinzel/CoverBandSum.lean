module

public import Schinzel.CoverSupport

@[expose] public section

/-!
# Linear combinations of rows on a cyclic cover

A common support strip is preserved under linear combinations over
the coefficient field. This allows one elimination bound for every
linear dependence among the evaluated rows.
-/

namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {q a : ℕ} {l u : ℤ}

theorem CoverBand.sum {ι : Type*} {s : Finset ι} {f : ι → Polynomial (K[X])}
    (h : ∀ i ∈ s, CoverBand q a l u (f i)) :
    CoverBand q a l u (∑ i ∈ s, f i) := by
  intro j
  rw [finsetSum_coeff]
  exact WeightBand.sum fun i hi => h i hi j

theorem CoverBand.C_mul {P : Polynomial (K[X])} (h : CoverBand q a l u P) (c : K) :
    CoverBand q a l u (C (C c) * P) := by
  intro j
  rw [coeff_C_mul, C_mul']
  exact (h j).smul c

end Schinzel
