module

public import Schinzel.ToricGraph
public import Schinzel.ToricMonicPull
public import Schinzel.IntermediateCorners

@[expose] public section

/-!
# Two geometric ingredients for the bounded Bertini theorem

The reduction separates the lower-dimensional restriction over the
function field of the free coordinate from the intersection calculation
on a surface. The latter involves only two base variables. In the
surface statement A may have multiplicities on the surface, since it
will come from the reduced equation before restriction.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial Matrix

def slope (B : ℕ) : Vec 2 := ![1,(B:ℤ)]

/-- Keep a largest coordinate as a free variable, restricting all
other coordinates to a one-parameter subgroup. Only the existence of
such a nonnegative chart, preserving irreducibility on the first d
scalar covers, is used below. -/
def SurfaceRestriction (K : Type*) [Field K] (n A : ℕ) : Prop :=
  ∀ s D : ℕ, 3 ≤ s → s ≤ n → 2 ≤ D → ∀ p : Polynomial (Laurent K s),
    p.Monic → 2 ≤ p.natDegree → p.natDegree ≤ D →
    (∀ i, p.coeff i ∈ window K s D) → PowerStable p → Ordered (branch p) →
    ∀ w : Vec s, (∀ i, 0 < w i) → NoShortRelation (D^A) w →
      ∃ U : Rect s 2, (∀ i j, 0 ≤ U i j) ∧ U *ᵥ slope (radius w) = w ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ p.natDegree →
          Irreducible ((p.map (chartPull U)).map (powerField K 2 j))

/-- The surface geometry still required. After the two corners have
been chosen, one of the first d power maps must furnish a trivial
local sheet. A splitting along the graph then gives the numerical
pairing data, with the local resultant estimate supported at contacts.
The two divisibilities on A say it cuts out the same divisor support. -/
def SurfaceIntersections (K : Type*) [Field K] : Prop :=
  ∀ (q : Polynomial (Laurent K 2)) (B : ℕ), 0 < B → q.Monic → 2 ≤ q.natDegree →
    Ordered (branch q) → spec (slope B) (branch q) ≠ 0 →
    (∀ j : ℕ, 1 ≤ j → j ≤ q.natDegree → Irreducible (q.map (powerField K 2 j))) →
    ¬ Irreducible (q.map (lineField (slope B))) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ q.natDegree ∧
      let Δ := branch (q.map (pull (scale 2 j)))
      ∀ A : Laurent K 2, A ∣ Δ → (∃ k : ℕ, Δ ∣ A^k) →
        ∃ (f : K[X]) (S : Finset Kˣ),
          f.toLaurent ∣ spec (slope B) Δ ∧
          (∀ x ∈ S, (X - C (x:K)).toLaurent ^ 2 ∣ spec (slope B) A) ∧
          GraphPairing B q.natDegree (∑ x ∈ S, f.rootMultiplicity (x:K))

end Schinzel.Toric
