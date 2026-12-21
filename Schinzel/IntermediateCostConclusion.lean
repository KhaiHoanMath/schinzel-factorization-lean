module

public import Schinzel.RamHeightRecords

@[expose] public section

/-!
# Uniform finite-place loss for primitive lines

The two vanishing hypotheses use the same range predicate in every
residue field. All the bounds on the critical loci, their residue
discriminants and the multiplicity of embeddings have been included.
-/

namespace Schinzel.FiniteContact
open Witt.LineAtlas

variable {n : ℕ} {F : Laurent ℚ (n+1)} {D : ℝ}

theorem uniformCosts_of_witt
    (P : ∀ (L : Type) [Field L] [NumberField L], RangePredicate L)
    (hP : ∀ (L : Type) [Field L] [NumberField L], RangeTop (P L))
    (hW : ∀ (L : Type) [Field L] [NumberField L], AffineTheorem (P L))
    (hn : 2 ≤ n+1) (hd : 0 < D) : UniformCosts F D :=
  (indexedDescent F).uniformCosts P hP hW (by omega) hd

end Schinzel.FiniteContact
