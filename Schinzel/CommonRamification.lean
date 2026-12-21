module

public import Schinzel.CommonFactorization
public import Schinzel.ArchConclusion
public import Schinzel.RamSimpleProduct
public import Schinzel.ToricAbsolute
public import Schinzel.ToricReduction

@[expose] public section

/-!
# The remaining estimates after the common-zero argument

The root-height, degree, rigidity and simplicity statements of Section
3.1 now hold in arbitrary dimension. The estimates for the critical
points and the geometric form of the specialization bound are distinct
inputs to the final implication.
-/

namespace Schinzel
open LaurentPolynomial
universe v
variable {n A : ℕ} {K : Type*} [Field K] [NumberField K] {J : Laurent K n}

theorem RamHeight.regular_all (hn : 2 ≤ n) (hi : Irreducible J) (hr : FullRank J) :
    ∃ C : ℝ, 0 < C ∧ Outside (fun a : Vec n =>
      ∀ (L : Type v) [Field L] [NumberField L] [Algebra K L] (pb : PowerBasis K L) (z : Lˣ),
      (z : L) = pb.gen → (∀ k : ℕ, 0 < k → z^k ≠ 1) →
      eval₂ (algebraMap K L) z (spec a J) = 0 → RamHeight.Regular J a z C) :=
  RamHeight.outside_regular (commonZeros_all K n) hn hi hr

theorem squarefree_core_all (hn : 2 ≤ n) (hi : Irreducible J) (hr : FullRank J) :
    Outside (fun a => Squarefree (core (spec a J))) :=
  outside_squarefree_core (commonZeros_all K n) hn hi hr

theorem rationalRamification_of_critical_bounds {F : Laurent ℚ n}
    (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F)
    (ha : Arch.UniformFrames F) (hf : ∀ D : ℝ, 0 < D → FiniteLoss F D) :
    RationalRamification F :=
  rationalRamification_of_common_losses hn hi hr (commonZeros_all ℚ n)
    fun D hD => ⟨ha.archimedeanLoss hn hi.ne_zero hr hD.le, hf D hD⟩

theorem theoremA_of_ramification_geometric
    (ha : ∀ r : ℕ, 2 ≤ r → r ≤ n →
      ∀ R : Laurent ℚ r, Irreducible R → FullRank R → RationalRamification R)
    (hb : GeometricToricBertini (AlgebraicClosure K) n A) :
    TheoremA K n :=
  theoremA_of_ramification_bertini ha hb.descend

theorem theoremA_of_critical_bounds_geometric
    (ha : ∀ r : ℕ, 2 ≤ r → r ≤ n → ∀ R : Laurent ℚ r, Irreducible R → FullRank R →
      Arch.UniformFrames R ∧ ∀ D : ℝ, 0 < D → FiniteLoss R D)
    (hb : GeometricToricBertini (AlgebraicClosure K) n A) :
    TheoremA K n := by
  refine theoremA_of_ramification_geometric ?_ hb
  intro r hr hle R hi hf
  obtain ⟨h₁,h₂⟩ := ha r hr hle R hi hf
  exact rationalRamification_of_critical_bounds hr hi hf h₁ h₂

end Schinzel
