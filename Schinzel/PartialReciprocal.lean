module

public import Schinzel.Autocorrelation

@[expose] public section

/-!
# Bounded Laurent polynomials with a prescribed autocorrelation

The bound on the number of terms fixes the exceptional hyperplanes.
The exponents and coefficients may still be chosen after the direction.
-/

noncomputable section
namespace Schinzel
variable {K : Type*} [Field K] {n : ℕ}

/-- On a stable generic line, the autocorrelation of the specialization
determines every solution with at most M terms up to a Laurent unit and
inversion. This assertion is independent of the characteristic. -/
theorem outside_partial (hn : 0 < n) (F : Laurent K n) (M : ℕ) :
    Outside (fun a => StableAlong F a → ∀ H : LaurentPolynomial K,
      H.coeff.support.card ≤ M →
      spec a F * RankOne.power (-1) (spec a F) = H * RankOne.power (-1) H →
      Associated H (spec a F) ∨ Associated H (RankOne.power (-1) (spec a F))) := by
  simpa only [rev_refl] using outside_star_partial (RingEquiv.refl K) (fun _ => rfl) hn F M

end Schinzel
