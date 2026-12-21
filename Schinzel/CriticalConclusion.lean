module

public import Schinzel.ArchComplete
public import Schinzel.ToricCriterion

@[expose] public section

/-!
# Combining the arithmetic and geometric estimates

The linked proof discharges the range and vanishing hypotheses here.
In particular, the archimedean estimate needs no assumption on the
number, heights or residue fields of critical points.
-/

namespace Schinzel
open Witt.LineAtlas

variable {n : ℕ} {K : Type*} [Field K] [NumberField K]

def IntegralFiniteBounds (n : ℕ) : Prop :=
  ∀ r : ℕ, 2 ≤ r+1 → r+1 ≤ n → ∀ R : Laurent ℚ (r+1), Irreducible R → FullRank R →
    (∀ i ∈ R.coeff.support, ∃ z : ℤ, R.coeff i = z) →
    ∀ D : ℝ, 0 < D → FiniteContact.UniformCosts R D

variable (P : ∀ (L : Type) [Field L] [NumberField L], RangePredicate L)
  (hP : ∀ (L : Type) [Field L] [NumberField L], RangeTop (P L))
  (hW : ∀ (L : Type) [Field L] [NumberField L], AffineTheorem (P L))

include hP hW

theorem IntegralFiniteBounds.critical (hf : IntegralFiniteBounds n) : IntegralCriticalBounds n :=
  fun r hr hn F hi hfull hint =>
    ⟨Arch.omissionCost_of_witt P hP hW hr F,hf r hr hn F hi hfull hint⟩

theorem theoremA_of_witt_finite_surfaces (hf : IntegralFiniteBounds n)
    (hg : SurfaceBounds K n) : TheoremA K n :=
  theoremA_of_integral_costs_surface_tower (hf.critical P hP hW) hg

end Schinzel
