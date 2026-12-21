module

public import Schinzel.ToricSplittingCriterion
public import Schinzel.ToricAJWeierstrass
public import Schinzel.IntermediateStandardAJ
public import Schinzel.ToricAJZero
public import Schinzel.ToricAJInfinity
public import Schinzel.ToricMovingVertical
public import Schinzel.ToricVerticalEnds

@[expose] public section

/-!
# From two-variable Abhyankar–Jung to the surface estimate

The simultaneous power substitution at a corner suffices at all
three kinds of point. At the ends and at a transverse intersection
we first remove the unnecessary ramification in the second parameter.
-/

namespace Schinzel
open Toric

universe u
variable {K : Type u} [Field K] {n : ℕ}

theorem Toric.VerticalAJ.ends [CharZero K]
    (h : VerticalAJ (AlgebraicClosure K)) : TwoEndSplitting K := by
  apply VerticalSplitting.ends
  intro P hm hd
  exact ⟨splitAtZero_of_vertical h hm hd,splitAtInfinity_of_vertical h hm hd⟩

theorem surfaceBounds_of_branches [CharZero K]
    (h : OverTower GeometricBranch (AlgebraicClosure K) (n-1)) :
    SurfaceBounds K n :=
  surfaceBounds_of_local_splitting h
    (h.imp fun _ _ _ hL => (IrreducibleLocalAJ.classicalAJ hL).vertical.ends)
    (h.imp fun _ _ _ hL => (IrreducibleLocalAJ.classicalAJ hL).vertical.crossing)

theorem Toric.OverTower.of_all [CharZero K]
    {P : ∀ (L : Type u) [Field L], Prop}
    (h : ∀ (L : Type u) [Field L] [CharZero L], P L) :
    OverTower P K n := by
  induction n generalizing K with
  | zero => trivial
  | succ n ih =>
    rw [OverTower]
    let _ := charZero_of_injective_algebraMap
      (algebraMap K (FractionRing (Laurent K 1))).injective
    exact ⟨h K,ih⟩

/-- The classical theorem is needed only with two parameters.
No bound on the ramification index is required. -/
theorem surfaceBounds_of_abhyankar_jung [CharZero K]
    (h : ∀ (L : Type u) [Field L] [CharZero L] [IsAlgClosed L], ClassicalAJ L) :
    SurfaceBounds K n :=
  surfaceBounds_of_branches (OverTower.of_all fun L _ _ =>
    (h (AlgebraicClosure L)).weierstrass.irreducibleLocalAJ)

end Schinzel
