module

public import Schinzel.WeakDescent
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

/-!
# The Mahler measure in the multiplicative height

For the unnormalized number field height, each conjugate contributes once
for every extension of its embedding to the ambient field. The remaining
factor accounts for denominators.
-/

namespace Schinzel

open Polynomial Module NumberField IntermediateField

variable {E : Type*} [Field E] [NumberField E]

/-- The archimedean part of the height, including the multiplicity of each
conjugate, is a power of the measure of the monic minimal polynomial. -/
theorem mahler_pow_eq_arch_product (x : E) :
    ((minpoly ℚ x).map (algebraMap ℚ ℂ)).mahlerMeasure ^ finrank ℚ⟮x⟯ E =
      ∏ v : InfinitePlace E, max (v x) 1 ^ v.mult := by
  classical
  rw [mahler_all_embeddings, ← Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ)
    (fun σ => max 1 ‖σ x‖) (fun σ => max 1 ‖σ x‖) (fun _ => rfl)]
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun σ => max 1 ‖σ x‖)]
  have hf (v : InfinitePlace E) (σ : E →+* ℂ)
      (hσ : σ ∈ ({σ | InfinitePlace.mk σ = v} : Finset _)) :
      max 1 ‖σ x‖ = max (v x) 1 := by
    rw [← (Finset.mem_filter.mp hσ).2, InfinitePlace.apply, max_comm]
  simp_rw [Finset.prod_congr rfl (hf _), Finset.prod_const, InfinitePlace.card_filter_mk_eq]

/-- A monic rational minimal polynomial contributes at most the multiplicative
height, whether or not the element is integral. -/
theorem mahler_le_mulHeight (x : E) :
    ((minpoly ℚ x).map (algebraMap ℚ ℂ)).mahlerMeasure ≤ Height.mulHeight₁ x := by
  have h₁ : 1 ≤ ((minpoly ℚ x).map (algebraMap ℚ ℂ)).mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
      rw [((minpoly.monic (IsIntegral.of_finite ℚ x)).map _).leadingCoeff, norm_one])
  refine (le_self_pow₀ h₁ (finrank_pos (R := ℚ⟮x⟯) (M := E)).ne').trans ?_
  rw [NumberField.mulHeight₁_eq, ← mahler_pow_eq_arch_product]
  exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans h₁) _)
    (one_le_finprod fun _ => le_max_right ..)

/-- A nonintegral element needs a denominator of at least two. -/
theorem two_le_mulHeight_of_not_integral {x : E} (h : ¬ IsIntegral ℤ x) :
    2 ≤ Height.mulHeight₁ x := by
  obtain ⟨n, hn, hle, hi⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have hn₁ : n ≠ 1 := by
    rintro rfl
    exact h (by simpa using hi)
  exact (show (2 : ℝ) ≤ n by exact_mod_cast (show 2 ≤ n by omega)).trans hle

end Schinzel
