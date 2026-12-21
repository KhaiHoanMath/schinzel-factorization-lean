module

public import Schinzel.ToricPointwise
public import Schinzel.RamificationComplete
public import Schinzel.SupportRank

@[expose] public section

/-!
# The local form of the geometric hypothesis

Each local assertion concerns two base variables. The ground fields
are the algebraic closure of the coefficient field and a finite list
of purely transcendental extensions. No uniform bound on the order
of a power substitution or on a pole at infinity is assumed.
-/

namespace Schinzel
open Toric Witt.LineAtlas

universe u

/-- Check a proposition on the first r fields in the tower obtained
by adjoining one independent variable at a time. -/
def Toric.OverTower (P : ∀ (L : Type u) [Field L], Prop) (K : Type u) [Field K] :
    ℕ → Prop
  | 0 => True
  | r+1 => P K ∧ OverTower P (FractionRing (Laurent K 1)) r

variable {K : Type u} [Field K] {n : ℕ}

theorem Toric.surface_of_local_towers [CharZero K]
    (ha : OverTower AbhyankarJung K n)
    (he : OverTower EndRegularity K n)
    (ht : OverTower CrossingRegularity K n) :
    SurfaceTower K n := by
  induction n generalizing K with
  | zero => trivial
  | succ n ih =>
    rw [OverTower] at ha he ht
    rw [SurfaceTower]
    let _ := charZero_of_injective_algebraMap
      (algebraMap K (FractionRing (Laurent K 1))).injective
    exact ⟨contact_of_local_regularity ha.1 he.1 ht.1,ih ha.2 he.2 ht.2⟩

theorem surfaceBounds_of_local_towers [CharZero K]
    (ha : OverTower AbhyankarJung (AlgebraicClosure K) (n-1))
    (he : OverTower EndRegularity (AlgebraicClosure K) (n-1))
    (ht : OverTower CrossingRegularity (AlgebraicClosure K) (n-1)) :
    SurfaceBounds K n := fun _ => surface_of_local_towers ha he ht

theorem theoremA_of_witt_local_towers [NumberField K]
    (P : ∀ (L : Type) [Field L] [NumberField L], RangePredicate L)
    (hP : ∀ (L : Type) [Field L] [NumberField L], RangeTop (P L))
    (hW : ∀ (L : Type) [Field L] [NumberField L], AffineTheorem (P L))
    (ha : OverTower AbhyankarJung (AlgebraicClosure K) (n-1))
    (he : OverTower EndRegularity (AlgebraicClosure K) (n-1))
    (ht : OverTower CrossingRegularity (AlgebraicClosure K) (n-1)) :
    TheoremA K n :=
  theoremA_of_witt_surfaces P hP hW (surfaceBounds_of_local_towers ha he ht)

end Schinzel
