module

public import Schinzel.StarCorrelation

@[expose] public section

/-!
# Stable divisors of an autocorrelation

When the ambient equation is a norm, its pullback can split. A single
stable divisor still has to occur on at least one side of any lifted
autocorrelation. Specializing again gives the divisibility on the line.
-/

namespace Schinzel
open scoped Matrix
variable {K : Type*} [Field K] {n : ℕ}

/-- Only the distinguished divisor F must remain irreducible along the line.
There is no irreducibility requirement on G. -/
theorem outside_star_divisor (σ : K ≃+* K) (hn : 0 < n) (F G : Laurent K n) (hFG : F ∣ G)
    (M : ℕ) :
    Outside (fun a => StableAlong F a → ∀ H : LaurentPolynomial K,
      H.coeff.support.card ≤ M →
      spec a G * Hermitian.rev σ (spec a G) = H * Hermitian.rev σ H →
      spec a F ∣ H ∨ spec a F ∣ Hermitian.rev σ H) := by
  let _ := laurent_ufd K n
  refine (outside_lift_star σ hn G M).mono ?_
  intro a ha hs H hM hc
  obtain ⟨U, c, P, hU, hu, hp, he⟩ := ha H hM hc
  have hd : pull U F ∣ P * starMirror σ P := by
    rw [he]
    exact dvd_mul_of_dvd_left (map_dvd (pull U) hFG) _
  rcases (hs U hU ⟨c, hu⟩).prime.dvd_or_dvd hd with h|h
  · left
    simpa only [spec_pull, hu, hp] using map_dvd (spec c) h
  · right
    simpa only [spec_pull, hu, hp, spec_starMirror] using map_dvd (spec c) h

theorem outside_partial_divisor (hn : 0 < n) (F G : Laurent K n) (hFG : F ∣ G) (M : ℕ) :
    Outside (fun a => StableAlong F a → ∀ H : LaurentPolynomial K,
      H.coeff.support.card ≤ M →
      spec a G * RankOne.power (-1) (spec a G) = H * RankOne.power (-1) H →
      spec a F ∣ H ∨ spec a F ∣ RankOne.power (-1) H) := by
  simpa only [rev_refl] using outside_star_divisor (RingEquiv.refl K) hn F G hFG M

end Schinzel
