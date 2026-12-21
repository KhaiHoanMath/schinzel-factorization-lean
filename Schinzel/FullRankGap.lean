module

public import Schinzel.RootGap
public import Schinzel.GapCut
public import Schinzel.GapHeight
public import Schinzel.RootClusters
public import Schinzel.ParallelQuantitative

@[expose] public section

/-!
# A global gap estimate for full rank equations

For irreducible full-rank equations the global bound needs no separation
hypothesis on individual monomials. Parallel short gaps give a cut into two
nonzero blocks to which the height estimate applies.
-/

namespace Schinzel
universe u

/-- Longer shortest relations allow a larger exponent in the height
bound. The constants depend only on the equation, independently of the
field containing the root. -/
theorem root_gap {K : Type*} [Field K] [NumberField K] {n : ℕ} {F : Laurent K n}
    (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F) :
    ∃ (B : ℝ) (C : ℕ), 1 ≤ B ∧ 0 < C ∧
      ∀ (E : Type u) [Field E] [Algebra K E] [NumberField E] (z : Eˣ) (a : Vec n) (g : ℕ),
        NoShortRelation (C * (g + 1)) a →
        LaurentPolynomial.eval₂ (algebraMap K E) z (spec a F) = 0 →
        Height.mulHeight₁ (z : E) ^ g ≤ B ^ Module.finrank ℚ E := by
  classical
  obtain ⟨B, hb, bound⟩ := gap_height.{u} F.coeff.support (fun i => F.coeff i)
  obtain ⟨C, hc, par⟩ := quantitative_parallel_gaps (by omega : 0 < n) F.coeff.support
  refine ⟨B, C, hb, hc, ?_⟩
  intro E _ _ _ z a g ha hz
  obtain ⟨v, hv, hpar⟩ := par g a ha
  rw [eval₂_spec_sum] at hz
  obtain ⟨t, r, b, ht, hs, hup, hlo, hsum, hne⟩ :=
    gap_cut hz (no_root_clusters hn hi hr a v hv z) hpar
  exact bound E (algebraMap K E) z (line a) g b t r ht hs hup hlo hsum hne

end Schinzel
