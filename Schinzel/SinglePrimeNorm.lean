module

public import Schinzel.SinglePrime
public import Schinzel.NormCore
public import Schinzel.NormRank

@[expose] public section

/-!
# A single prime in the rational norm

The norm may first be multiplied by a rational scalar and translated
by a monomial. No irreducibility or stability hypothesis is required.
-/

namespace Schinzel

variable {K : Type*} [Field K] [NumberField K] {n p : ℕ}
  {F : Laurent K n} {P : Laurent ℤ n}

theorem irreducible_spec_of_single_prime_norm (hn : 2 ≤ n) (hr : FullRank F)
    (he : Associated (rationalNorm F) (rational P)) (hp : MonomialAt P p) :
    Outside (fun a => Irreducible (spec a F)) := by
  have hf : F ≠ 0 := by
    have hc := hr.two_terms (by omega)
    rintro rfl
    simp at hc
  have hP := (hr.rationalNorm hf).of_dvd he.dvd
    (he.ne_zero_iff.mp (rationalNorm_ne_zero hf))
  refine (hp.generic hn hP).mono ?_
  intro a ha
  apply irreducible_of_rationalNorm
  rw [← spec_rationalNorm]
  exact (he.map (spec a)).symm.irreducible ha

theorem theoremA_of_single_prime_norm (hn : 2 ≤ n) (hr : FullRank F)
    (he : Associated (rationalNorm F) (rational P)) (hp : MonomialAt P p) :
    Irreducible F ∧ Conclusion F ∧ ∀ e : ℕ, 0 < e → FiniteRule F e := by
  have hi := irreducible_spec_of_single_prime_norm hn hr he hp
  exact ⟨irreducible_of_spec hi, conclusion_of_irreducible_spec hn hr hi,
    fun _ hm => finite_rule_of_irreducible_spec hn hr hi hm⟩

end Schinzel
