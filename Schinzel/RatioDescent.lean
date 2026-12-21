module

public import Schinzel.GapCoefficients
public import Schinzel.HeightPair
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

/-!
# Descent of the height of a ratio

Suppose two bounded integral coordinates over L have ratio c in K.
Taking their relative norms gives integral representatives for c^[L:K]
in K. Each complex embedding of K contributes at most B^[L:K], so the
relative degree cancels from the resulting bound.
-/

namespace Schinzel
open Module

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The relative norm at a fixed complex embedding of the ground field
is a product of exactly the relative degree many conjugates. -/
theorem norm_embedding_relative_le {x : L} {B : ℝ}
    (h : ∀ τ : L →+* ℂ, ‖τ x‖ ≤ B) (σ : K →+* ℂ) :
    ‖σ (Algebra.norm K x)‖ ≤ B ^ finrank K L := by
  let _ : Algebra K ℂ := σ.toAlgebra
  change ‖algebraMap K ℂ (Algebra.norm K x)‖ ≤ _
  rw [Algebra.norm_eq_prod_embeddings K ℂ, norm_prod]
  calc
    _ ≤ ∏ _ : L →ₐ[K] ℂ, B :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun τ _ => h τ.toRingHom)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, AlgHom.card K L ℂ]

/-- Only the ratio is required to be defined over the ground field. -/
theorem ratio_height_descent {c : K} {y : L} {B : ℝ}
    (hb : 1 ≤ B) (hy : y ≠ 0) (hi : IsIntegral ℤ y)
    (hi' : IsIntegral ℤ (algebraMap K L c * y))
    (ha : ∀ σ : L →+* ℂ, ‖σ y‖ ≤ B ∧ ‖σ (algebraMap K L c * y)‖ ≤ B) :
    Height.mulHeight₁ c ≤ B ^ finrank ℚ K := by
  have he : c ^ finrank K L * Algebra.norm K y = Algebra.norm K (algebraMap K L c * y) := by
    rw [map_mul, Algebra.norm_algebraMap]
  apply le_of_pow_le_pow_left₀ (finrank_pos (R := K) (M := L)).ne'
    (pow_nonneg (zero_le_one.trans hb) _)
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  apply mulHeight_power_pair (Algebra.norm_ne_zero_iff.mpr hy) (one_le_pow₀ hb)
  · intro σ
    rw [he]
    exact ⟨norm_embedding_relative_le (fun τ => (ha τ).1) σ,
      norm_embedding_relative_le (fun τ => (ha τ).2) σ⟩
  · intro v hv
    rw [he]
    exact ⟨nonarchimedean_le_one_of_integral (Algebra.isIntegral_norm K hi) v hv,
      nonarchimedean_le_one_of_integral (Algebra.isIntegral_norm K hi') v hv⟩

end Schinzel
