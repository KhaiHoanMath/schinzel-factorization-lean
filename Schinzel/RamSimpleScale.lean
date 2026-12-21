module

public import Schinzel.RankInductionInputs
public import Schinzel.Uniformity

@[expose] public section

/-!
# Removing primitivity in varying sections

A bounded power substitution is made simultaneously in the ambient
equation and in the equation on the intermediate torus. They still have
the same relation on every specialized core. The threshold in Capelli's
test is supplied by the fixed ambient equation, independently of the
varying torus and its factor.
-/

namespace Schinzel
open Matrix
open scoped Matrix

variable {K : Type*} [Field K] {n s : ℕ} {J : Laurent K n}

def StrongPrimitiveLines (J : Laurent K n) : Prop :=
  ∀ A : ℕ, ∃ k H : ℕ, ∀ (s T M : ℕ) (V : Rect n s) (L : Rect s n) (w : Vec s) (G : Laurent K s),
    2 ≤ s → s ≤ n → 1 ≤ T → 2 ≤ M → L * V = 1 → entryBound T V → entryBound T L →
    T^k ≤ M → NoShortRelation M w → radius (primitivePart (V *ᵥ w)) ≤ M^A →
    NoShortRelation H (V *ᵥ w) → FullRank G → CarriesCore J V G → StableAlong G w →
    StableAlong J (V *ᵥ w) → coordGcd (V *ᵥ w) = 1 → Irreducible (core (spec (V *ᵥ w) J))

end Schinzel
