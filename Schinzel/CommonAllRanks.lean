module

public import Schinzel.CommonPowerLower
public import Schinzel.RankInductionCommon

@[expose] public section

/-!
# Common zeros of two Laurent polynomials on a line

Induction on the dimension of the ambient torus supplies the lower
degree bound. Inside one dimension, descent through intermediate tori
rules out factors of that degree. The order of the two inductions
matters. Neither one uses the arithmetic irreducibility assertion.
-/

namespace Schinzel

/-- The only common zeros on sufficiently general lines are torsion,
over an arbitrary number field and with no bound on the direction. -/
theorem commonZeros_all (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    CommonZeros K n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      intro J G hi
      exact (not_irreducible_zero_dim J hi).elim
    by_cases h₁ : n = 1
    · subst n
      exact commonZeros_rank_one K
    intro J G hi hg he
    have hnd : ¬ J ∣ G := fun hd => he (hi.associated_of_dvd hg hd)
    exact outside_no_common_of_lower (by omega) hi hnd
      (common_degree_lower hi hnd fun r _ hr => ih r hr)

end Schinzel
