module

public import Schinzel.IntegralSplit
public import Schinzel.MonomialReduction
public import Schinzel.MonomialLine
public import Schinzel.NoReciprocalDivisor

@[expose] public section

/-!
# One prime and a single surviving term

The term surviving reduction need not be a vertex. In particular this
test applies to reciprocal polynomials with a surviving central term.
It excludes a reciprocal proper divisor of every generic specialization.
The reversal argument applies separately to each stable component.
-/

namespace Schinzel
variable {n p : ℕ} {F : Laurent ℤ n}

theorem MonomialAt.no_reciprocal (h : MonomialAt F p) (hn : 0 < n)
    (hr : FullRank (rational F)) :
    Outside (fun a => NoReciprocalDivisor (spec a (rational F))) := by
  refine (h.outside hn hr).mono ?_
  rintro a ⟨f, hf, h0, hm, hl, hc⟩ A B hab hA
  by_contra! hnu
  rw [hab] at hf
  obtain ⟨g, k, rfl, hg, hk, he⟩ := integral_split h0 hf.symm hnu.1 hnu.2 hA
  exact no_reciprocal_product h.prime hg hk he hm hl hc

theorem MonomialAt.stable (h : MonomialAt F p) (hn : 2 ≤ n)
    (hf : Irreducible (rational F)) (hr : FullRank (rational F)) :
    Outside (fun a => StableAlong (rational F) a → Irreducible (core (spec a (rational F)))) := by
  have hne : Outside (fun a => spec a (rational F) ≠ 0) :=
    ⟨collisionSet (rational F), fun _ => spec_ne_zero hf.ne_zero⟩
  have hn' : 0 < n := by omega
  refine (((h.no_reciprocal hn' hr).and hne).and
    ((outside_core_nonunit hn hf hr).and (flipLines_rat hn' _ hf hr))).mono ?_
  rintro a ⟨⟨ha, hb⟩, hu, hs⟩ hst
  exact ha.irreducible_of_split (isCore_core hb).dvd hu (hs hst)

/-- Both conclusions of Theorem A, with the second Smith invariant as
modulus, in all dimensions at least two under the single-prime test. -/
theorem theoremA_of_monomial_reduction (hn : 2 ≤ n)
    (hf : Irreducible (rational F)) (hr : FullRank (rational F)) (h : MonomialAt F p) :
    Conclusion (rational F) := by
  have hn' : 0 < n := by omega
  have hfin := finite_rule_of_no_reciprocal_divisor hn hf hr (flipLines_rat hn')
    (h.no_reciprocal hn' hr)
  exact ⟨hfin.forget, fun _ _ => hfin⟩

end Schinzel
