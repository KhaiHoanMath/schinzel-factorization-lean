module

public import Schinzel.ToricTower
public import Schinzel.IntegralRamification

@[expose] public section

/-! # Surface criterion for Theorem A

For every dimension the geometric argument is reduced to two base
variables. In the plane there is no geometric input.
-/

namespace Schinzel

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- In rank at least three use the surface criterion over the algebraic
closure and its successive rational function fields. -/
def SurfaceBounds (K : Type*) [Field K] (n : ℕ) : Prop :=
  3 ≤ n → Toric.SurfaceTower (AlgebraicClosure K) (n-1)

theorem SurfaceBounds.monic (h : SurfaceBounds K n) :
    ∃ A, MonicLineBertini (AlgebraicClosure K) n A := by
  by_cases hn : 3 ≤ n
  · exact (h hn).monic
  · exact ⟨1,fun _ _ hs hs' => by omega⟩

theorem theoremA_of_integral_costs_surface_tower (h : IntegralCriticalBounds n)
    (hg : SurfaceBounds K n) : TheoremA K n := by
  obtain ⟨_,hmono⟩ := hg.monic
  exact theoremA_of_integral_costs_monic h hmono

end Schinzel
