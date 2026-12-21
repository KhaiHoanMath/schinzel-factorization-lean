module

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

namespace Schinzel
noncomputable section
open Polynomial

/-- Eisenstein's criterion over the rationals for an integral polynomial of
positive degree. The leading coefficient excludes p from the content, so
the hypotheses pass to the primitive part. -/
theorem eisenstein_rational {f : Polynomial ℤ} (hpos : 0 < f.natDegree)
    {p : ℕ} (hp : p.Prime) (hl : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (ho : ∀ i, i < f.natDegree → (p : ℤ) ∣ f.coeff i)
    (hc : ¬ (p : ℤ)^2 ∣ f.coeff 0) :
    Irreducible (f.map (algebraMap ℤ ℚ)) := by
  have hprime := Nat.prime_iff_prime_int.mp hp
  rw [f.eq_C_content_mul_primPart, leadingCoeff_mul, leadingCoeff_C] at hl
  have hcontent : ¬ (p : ℤ) ∣ f.content :=
    fun hd => hl (dvd_mul_of_dvd_left hd _)
  have hirr : Irreducible f.primPart := by
    refine irreducible_of_eisenstein_criterion
      ((Ideal.span_singleton_prime hprime.ne_zero).mpr hprime) ?_ ?_ ?_ ?_
      f.isPrimitive_primPart
    · exact fun hd => hl (dvd_mul_of_dvd_right (Ideal.mem_span_singleton.mp hd) _)
    · intro i hi
      have h := ho i (by simpa only [natDegree_primPart] using coe_lt_degree.mp hi)
      rw [f.eq_C_content_mul_primPart, coeff_C_mul] at h
      exact Ideal.mem_span_singleton.mpr ((hprime.dvd_or_dvd h).resolve_left hcontent)
    · simpa only [← natDegree_pos_iff_degree_pos, natDegree_primPart] using hpos
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rw [f.eq_C_content_mul_primPart, coeff_C_mul] at hc
      exact fun hd => hc (dvd_mul_of_dvd_right hd _)
  have hne : f.content ≠ 0 := mt content_eq_zero_iff.mp (ne_zero_of_natDegree_gt hpos)
  have hu : IsUnit (C (algebraMap ℤ ℚ f.content)) := by
    rw [isUnit_C, isUnit_iff_ne_zero]
    simpa using hne
  rw [f.eq_C_content_mul_primPart, Polynomial.map_mul, map_C]
  exact (associated_unit_mul_left _ _ hu).irreducible_iff.mpr
    ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast f.isPrimitive_primPart).mp hirr)

end
end Schinzel
