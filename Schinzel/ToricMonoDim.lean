module

public import Schinzel.ToricSurface

@[expose] public section

/-! # A fixed-dimensional monic specialization criterion -/
namespace Schinzel.Toric

open Polynomial

def MonoDim (K : Type*) [Field K] (s A : ℕ) : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∀ p : Polynomial (Laurent K s),
    p.Monic → 0 < p.natDegree → p.natDegree ≤ D →
    (∀ i, p.coeff i ∈ window K s D) → PowerStable p →
    ∀ r : Vec s, NoShortRelation (D^A) r → Irreducible (p.map (lineField r))

end Schinzel.Toric
