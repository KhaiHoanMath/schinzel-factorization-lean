module

public import Schinzel.DetectBound
public import Schinzel.RankInduction
public import Schinzel.RamSimpleScaled
public import Schinzel.ToricStrong

@[expose] public section

/-!
# From effective toric Bertini and ramification to Theorem A

The intermediate-rank induction uses separated test lines of polynomial
size. Their torsion contributions are controlled by the auxiliary
equation of DetectBound. The statements below impose no separation,
size or primitivity condition on the conclusion of Theorem A.
-/

namespace Schinzel
variable {K : Type*} [Field K] [NumberField K] {n A : ℕ}

theorem intermediateFactors_of_ramification_bertini (hn : 2 ≤ n)
    (ha : ∀ R : Laurent ℚ n, Irreducible R → FullRank R → RationalRamification R)
    (hb : ToricBertiniBound K n A)
    {J : Laurent K n} (hi : Irreducible J) (hr : FullRank J) :
    IntermediateFactors J := by
  refine intermediate_factors_of_lines hn hi hr
    (strongSectionLines_of_primitive hn ?_ hi hr) (test_detects J)
  intro P hp hf
  have hd := (lineRamification_of_rational ha hp hf).discriminants hn hp.ne_zero
  exact hd.strongPrimitiveLines hn hp hf hb

/-- The arithmetic assumption only concerns rational equations. The
effective specialization bound is over the requested ground field. -/
theorem theoremA_of_ramification_bertini
    (ha : ∀ r : ℕ, 2 ≤ r → r ≤ n →
      ∀ R : Laurent ℚ r, Irreducible R → FullRank R → RationalRamification R)
    (hb : ToricBertiniBound K n A) :
    TheoremA K n := by
  apply theoremA_of_ramification_bertini_intermediate ha hb
  intro r hr hs J hj hf
  have hn : 2 ≤ r := by omega
  exact intermediateFactors_of_ramification_bertini hn (ha r hn hs) (hb.restrict hs) hj hf

end Schinzel
