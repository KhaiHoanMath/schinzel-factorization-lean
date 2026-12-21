module

public import Schinzel.ToricEndSplitting

@[expose] public section

/-!
# Splitting at the ordered corners of a polynomial model

Clearing the Laurent denominators translates the support of the
discriminant. The end conditions may therefore be tested directly
on ordinary monic polynomials with ordered discriminant support.
-/

namespace Schinzel.Toric
open Polynomial

universe u

/-- Local splitting on both ends of the graph. No bound on the
extension degree or on the pole order at infinity is required. -/
def OrderedSplitting (K : Type u) [Field K] : Prop :=
  ∀ (P : Polynomial (Polynomial (K[X]))) (B : ℕ),
    0 < B → P.Monic → 2 ≤ P.natDegree →
    Ordered (branch (P.map cornerBase)) → branch (P.map cornerBase) ≠ 0 →
      SplitAtZero (P.map (graphSubstitution B)) ∧
        SplitAtInfinity (P.map (graphSubstitution B))

variable {K : Type u} [Field K] [CharZero K]

theorem OrderedSplitting.ends (h : OrderedSplitting K) : EndSplitting K := by
  intro q P B hB _ hd ho hn hmodel
  obtain ⟨hp,hp'⟩ := hmodel.ordered ho (fun e => hn (by rw [e,map_zero]))
  exact h P B hB hmodel.1 (hd.trans_eq hmodel.natDegree.symm) hp hp'

theorem OrderedSplitting.regularity (h : OrderedSplitting K) : EndRegularity K :=
  h.ends.regularity

end Schinzel.Toric
