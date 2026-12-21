module

public import Schinzel.DiscriminantHeight

@[expose] public section

/-!
# The finite discriminant sum over the rationals

For a polynomial with Gauss norm one at every finite prime, the
discriminant height is the logarithm of the ordinary absolute value
of its discriminant. We use the product formula before specializing
the archimedean sum to the unique real place of the rationals.
-/

namespace Schinzel
open NumberField Polynomial Real

theorem rational_discriminant_height {H : ℚ[X]} (hd : H.discr ≠ 0)
    (hg : ∀ v : FinitePlace ℚ, gauss v H = 1) :
    discriminantHeight H = log |(H.discr : ℝ)| := by
  let S := (FinitePlace.hasFiniteMulSupport hd).toFinset
  have hs : Function.support (fun v : FinitePlace ℚ => log (v H.discr)) ⊆ S := by
    intro v hv
    exact (Set.Finite.mem_toFinset _).mpr (show v H.discr ≠ 1 from
      fun he => hv (by simp [he]))
  have hp := determinant_product_formula hd S (Finset.Subset.refl _)
  have hm : (default : InfinitePlace ℚ).mult = 1 := by
    simpa only [Fintype.sum_unique, Module.finrank_self] using
      (InfinitePlace.sum_mult_eq (K := ℚ))
  have hw : (default : InfinitePlace ℚ) H.discr = |(H.discr : ℝ)| := by
    rw [← Real.norm_eq_abs, Rat.norm_cast_real]
    simpa only [Rat.cast_id] using
      (InfinitePlace.map_ratCast (default : InfinitePlace ℚ) H.discr)
  rw [Fintype.sum_unique, hm, Nat.cast_one, one_mul, hw] at hp
  simp only [discriminantHeight, hg, one_pow, div_one, Module.finrank_self, Nat.cast_one]
  rw [finsum_eq_sum_of_support_subset _ hs]
  linarith only [hp]

end Schinzel
