module

public import Schinzel.FibreReduction
public import Schinzel.ToricVisible

@[expose] public section

/-!
# The two inputs to descending rank induction

The line estimate is needed only when the restricted direction
has a polynomial lower bound for its first relation. The detection
estimate concerns arbitrary visible factors on a single direction
satisfying a separation condition for short exponents.
-/

namespace Schinzel
open Matrix
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}

def StrongSectionLines (J : Laurent K n) : Prop :=
  ∀ A : ℕ, ∃ k H : ℕ, ∀ (s T M : ℕ) (V : Rect n s) (L : Rect s n) (w : Vec s) (G : Laurent K s),
    2 ≤ s → s ≤ n → 1 ≤ T → 2 ≤ M → L * V = 1 → entryBound T V → entryBound T L →
    T^k ≤ M → NoShortRelation M w → radius (primitivePart (V *ᵥ w)) ≤ M^A →
    NoShortRelation H (V *ᵥ w) → FullRank G → CarriesCore J V G → StableAlong G w →
    StableAlong J (V *ᵥ w) → Irreducible (core (spec (V *ᵥ w) J))

def TestDetects (J : Laurent K n) : Prop :=
  ∀ b : ℕ, ∃ p H : ℕ, 1 ≤ p ∧ ∀ (r D : ℕ) (U : Rect n r), 2 ≤ r → r ≤ n → 2 ≤ D → H ≤ D →
    entryBound D U → chartPull U J ≠ 0 → ∀ d : Vec r, NoShortRelation (D^p) d →
    radius d ≤ D^((p+1)*(n+3)) →
    (∀ v : Vec r, v ≠ 0 → radius v ≤ D^2 → radius d ≤ D^b * (v ⬝ᵥ d).natAbs) →
    ∀ Q : Laurent K r, Irreducible Q → Q ∣ chartPull U J → Visible Q → ¬ TorsionOnly (spec d Q)

end Schinzel
