module

public import Schinzel.RankInductionInputs

@[expose] public section

/-!
# Arithmetic input for the common-zero descent

The lower bound applies only to ordinary irreducible factors with a
nontorsion root. The exceptional hyperplanes may depend on the
exponent, but are independent of the factor and the direction.
-/

namespace Schinzel
open scoped Polynomial

variable {K : Type*} [Field K] {n : ℕ}

def CommonDegreeLower (J G : Laurent K n) : Prop :=
  ∀ k : ℕ, 1 ≤ k → Outside (fun a => ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 →
    ¬ TorsionOnly p.toLaurent → p.toLaurent ∣ spec a J → p.toLaurent ∣ spec a G →
      radius a ^ (k-1) ≤ p.natDegree ^ k)

end Schinzel
