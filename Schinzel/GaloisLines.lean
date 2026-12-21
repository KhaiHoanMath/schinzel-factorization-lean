module

public import Schinzel.GaloisBase
public import Schinzel.GrowingFactors

@[expose] public section

/-!
# The obstruction over a Galois number field

Enlarging the ground field preserves geometric stability. A splitting
over the original field persists over its normal closure. The normal
closure is taken before replacing the equation by one with full
support lattice, so the latter operation leaves the base field Galois.
-/

noncomputable section
namespace Schinzel

universe u
variable {n : ℕ}

theorem theoremA_iff_galois_stable :
    (∀ (K : Type u) [Field K] [NumberField K], TheoremA K n) ↔
      (∀ (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K],
        ∀ r : ℕ, 2 ≤ r → r ≤ n → AbsolutelyStableLines K r) := by
  rw [theoremA_iff_absolutely_stable]
  constructor
  · exact fun h E _ _ _ => h E
  intro h E _ _ r h2 hr J hi hj
  obtain ⟨L, hL, hN, hG, g, hg, rg, hs, hc⟩ := galois_equation hi hj
  exact (hc.and (h L r h2 hr g hg rg)).mono fun a ha hp ht =>
    ha.1 (ha.2 hp (hs a ht))

/-- Theorem A over Galois number fields alone would imply the full
number-field theorem, including its prescribed lattice. -/
theorem theoremA_iff_galois :
    (∀ (K : Type u) [Field K] [NumberField K], TheoremA K n) ↔
      (∀ (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K], TheoremA K n) := by
  refine ⟨fun h E _ _ _ => h E, fun h => theoremA_iff_galois_stable.mpr ?_⟩
  intro E _ _ _ r h2 hr
  apply GeometricPrimitive.absolute
  intro J hi hj
  exact theoremA_iff_primitive_ranks.mp (h E) r h2 hr J (irreducible_of_geometric hi) hj

/-- An equivalent form of the universal theorem with simultaneous
restrictions on the field, equation, stability, content and degrees. -/
theorem theoremA_iff_galois_growing :
    (∀ (K : Type u) [Field K] [NumberField K], TheoremA K n) ↔
      (∀ (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K],
        ∀ r : ℕ, 2 ≤ r → r ≤ n →
        ∀ Q : Laurent K r, Irreducible (geometric Q) → SaturatedSupport Q →
          ∀ m : ℕ, m = 1 ∨ m.Prime ∨ m = 4 → ¬ GrowingSplits Q m) := by
  refine ⟨fun h E _ _ _ => theoremA_iff_no_growing_splits.mp h E,
    fun h => theoremA_iff_galois_stable.mpr ?_⟩
  intro E _ _ _ r h2 hr
  apply SaturatedLines.primitive
  intro Q hi hs
  exact bounded_of_no_growing_splits h2 (irreducible_of_geometric hi) hs.fullRank
    (h E r h2 hr Q hi hs)

end Schinzel
