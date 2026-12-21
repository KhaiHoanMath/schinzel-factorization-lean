module

public import Schinzel.ToricLocalCriterion
public import Schinzel.ToricMovingSplit
public import Schinzel.ToricLocalSplitting
public import Schinzel.IntermediateIrreducibleAJ

@[expose] public section

/-!
# Local splitting criterion

The input about power series at the chosen corner is needed only
for irreducible equations of degree at least three without a simple
root on the closed fibre. At the two ends and at a transverse intersection,
one may work with a splitting of the original cover. In particular
the remaining hypotheses are independent of the global factorization
of the restriction to a graph.
-/

namespace Schinzel
open Toric

universe u

/-- Ask for a branch over the algebraic closure of the current
ground field, allowing any positive ramification index. -/
def Toric.GeometricBranch (K : Type u) [Field K] : Prop :=
  IrreducibleLocalAJ (AlgebraicClosure K)

variable {K : Type u} [Field K] {n : ℕ}

theorem Toric.OverTower.imp {P Q : ∀ (L : Type u) [Field L], Prop} [CharZero K]
    (h : OverTower P K n) (f : ∀ (L : Type u) [Field L] [CharZero L], P L → Q L) :
    OverTower Q K n := by
  induction n generalizing K with
  | zero => trivial
  | succ n ih =>
    rw [OverTower] at h ⊢
    let _ := charZero_of_injective_algebraMap
      (algebraMap K (FractionRing (Laurent K 1))).injective
    exact ⟨f K h.1,ih h.2⟩

theorem surfaceBounds_of_local_splitting [CharZero K]
    (ha : OverTower GeometricBranch (AlgebraicClosure K) (n-1))
    (he : OverTower TwoEndSplitting (AlgebraicClosure K) (n-1))
    (ht : OverTower CrossingSplitting (AlgebraicClosure K) (n-1)) :
    SurfaceBounds K n :=
  surfaceBounds_of_local_towers
    (ha.imp fun L _ _ h => sheet_of_higher_local (algebraMap L (AlgebraicClosure L)) (higher_of_irreducible h))
    (he.imp fun _ _ _ h => h.regularity)
    (ht.imp fun _ _ _ h => h.regularity)

end Schinzel
