module

public import Schinzel.ToricSheetChoice
public import Schinzel.ToricModels
public import Schinzel.ToricGraphFactor

@[expose] public section

/-!
# Two local questions for a monic cover

At the corner one asks for a single formal sheet after a bounded power
substitution. Along the graph one asks for regularity of lifted factors
off the contact divisor and for a bound at infinity independent of the
transverse order.
-/

namespace Schinzel.Toric
open Polynomial Hensel

/-- A formal root over the geometric corner in a polynomial model. -/
def CornerRoots (K : Type*) [Field K] : Prop :=
  ∀ q : Polynomial (Laurent K 2), q.Monic → 2 ≤ q.natDegree →
    Ordered (branch q) → branch q ≠ 0 →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ q.natDegree ∧
      ∃ P : Polynomial (Polynomial (K[X])),
        OrdinaryModel (q.map (pull (scale 2 j))) P ∧
          ∃ x, (P.map (formalSeries (algebraMap K (AlgebraicClosure K)))).IsRoot x

/-- The local regularity required of the transverse lifts. -/
def GraphRegularity (K : Type*) [Field K] : Prop :=
  ∀ (q : Polynomial (Laurent K 2)) (P : Polynomial (Polynomial (K[X]))) (B : ℕ),
    0 < B → q.Monic → 2 ≤ q.natDegree → Ordered (branch q) →
    spec (slope B) (branch q) ≠ 0 → OrdinaryModel q P →
    ∀ A : Laurent K 2, A ∣ branch q → (∃ k : ℕ, branch q ∣ A^k) →
    ∀ F G : GraphFactor K, LiftedPair (P.map (graphSubstitution B)) F G →
      0 < (layer F 0).natDegree → 0 < (layer G 0).natDegree →
      LiftRegular B (branch q) A F G

def LocalSheets (K : Type*) [Field K] : Prop := CornerRoots K ∧ GraphRegularity K

end Schinzel.Toric
