module

public import Schinzel.Laurent
public import Schinzel.FactorExistence
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

@[expose] public section

/-!
# Minimal primes of the intersection of two Laurent hypersurfaces

The Laurent ring is Noetherian. Its minimal primes over the two
equations form a finite list, independent of the point or line used
to find a common zero.
-/

namespace Schinzel

/-- Every prime containing F and G contains a member of one fixed
finite set of primes containing F and G. -/
theorem finite_curve_primes {K : Type*} [Field K] {n : ℕ} (F G : Laurent K n) :
    ∃ S : Finset (Ideal (Laurent K n)),
      (∀ P ∈ S, P.IsPrime ∧ F ∈ P ∧ G ∈ P) ∧
      ∀ Q : Ideal (Laurent K n), Q.IsPrime → F ∈ Q → G ∈ Q → ∃ P ∈ S, P ≤ Q := by
  classical
  let _ := laurent_noetherian K n
  let I := Ideal.span ({F, G} : Set (Laurent K n))
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  have hI (P : Ideal (Laurent K n)) : I ≤ P ↔ F ∈ P ∧ G ∈ P := by
    simp [I, Ideal.span_le, Set.insert_subset_iff]
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro P hP
    have hp : I.IsMinimalPrime P := hfin.mem_toFinset.mp hP
    exact ⟨hp.isPrime, (hI P).mp hp.le⟩
  · intro Q hQ hF hG
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le ((hI Q).mpr ⟨hF, hG⟩)
    exact ⟨P, hfin.mem_toFinset.mpr hP, hPQ⟩

end Schinzel
