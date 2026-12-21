module

public import Schinzel.RamHeightLift
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

/-!
# Valuation form of the Hensel bound

The estimate uses a multiplicative valuation. It applies to any
ordered value group, including the valuations at the irreducible
factors of the specialized discriminant.
-/

namespace Schinzel.Toric.Hensel
open Polynomial

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {f g : (PowerSeries K)[X]}

theorem valuation_poles (hf : f.Monic) (hg : g.Monic)
    (df : 0 < f.natDegree) (dg : 0 < g.natDegree)
    (hp : ∀ r i, v (PowerSeries.coeff r ((f*g).coeff i)) ≤ 1)
    (r i : ℕ) :
    v ((f.map PowerSeries.constantCoeff).resultant (g.map PowerSeries.constantCoeff)) ^
      (2*r-1) * v (PowerSeries.coeff r (f.coeff i)) ≤ 1 := by
  rw [← map_pow,← map_mul]
  exact monic_poles (R := v.integer) hf hg df dg hp r i

theorem integral_at_unit_resultant (hf : f.Monic) (hg : g.Monic)
    (df : 0 < f.natDegree) (dg : 0 < g.natDegree)
    (hp : ∀ r i, v (PowerSeries.coeff r ((f*g).coeff i)) ≤ 1)
    (he : v ((f.map PowerSeries.constantCoeff).resultant (g.map PowerSeries.constantCoeff)) = 1)
    (r i : ℕ) : v (PowerSeries.coeff r (f.coeff i)) ≤ 1 := by
  simpa only [he,one_pow,one_mul] using valuation_poles v hf hg df dg hp r i

end Schinzel.Toric.Hensel
