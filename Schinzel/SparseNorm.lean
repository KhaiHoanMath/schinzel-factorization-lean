module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Analysis.Polynomial.MahlerMeasure

@[expose] public section

/-!
# A norm estimate for sparse polynomial values

Taking norms of Q(z)^k / p supplies a lower bound on the product of the
conjugates of Q(z). The triangle inequality bounds the same product from
above using the coefficient sum and the multiplicative height of z.
-/

namespace Schinzel
open Polynomial NumberField

variable {L : Type*} [Field L] [NumberField L]

/-- The product over all embeddings of the absolute values of a nonzero
algebraic integer is at least one. -/
theorem one_le_prod_embeddings {x : L} (hx : x ≠ 0) (hi : IsIntegral ℤ x) :
    1 ≤ ∏ φ : L →+* ℂ, ‖φ x‖ := by
  let a : 𝓞 L := ⟨x, hi⟩
  have ha : a ≠ 0 := fun h => hx (congrArg (fun y : 𝓞 L => (y : L)) h)
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom L ℂ) (fun f => ‖f x‖)
    (fun φ => ‖φ x‖) (fun _ => by simp [RingHom.equivRatAlgHom_apply]),
    ← norm_prod, ← Algebra.norm_eq_prod_embeddings, eq_ratCast, Complex.norm_ratCast]
  change 1 ≤ |((Algebra.norm ℚ (a : L)) : ℝ)|
  rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
  exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)

omit [NumberField L] in
/-- An estimate for one complex embedding. -/
theorem norm_embedding_aeval_le (φ : L →+* ℂ) (z : L) (Q : ℤ[X]) :
    ‖φ (aeval z Q)‖ ≤ (Q.map (algebraMap ℤ ℂ)).sum (fun _ x => ‖x‖) *
      max 1 ‖φ z‖ ^ Q.natDegree := by
  rw [aeval_def, hom_eval₂,
    show φ.comp (algebraMap ℤ L) = algebraMap ℤ ℂ from Subsingleton.elim _ _,
    ← eval_map, eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) i).trans ?_
  exact pow_le_pow_right₀ (le_max_left _ _) ((le_natDegree_of_mem_supp _ hi).trans natDegree_map_le)

/-- If a large rational integer divides a fixed power of a nonzero
polynomial value, it is bounded uniformly as long as the degree grows
at most linearly in the degree of the field. -/
theorem sparse_norm_bound {z : L} {Q : ℤ[X]} {k p C : ℕ} {B : ℝ}
    (hp : 0 < p) (hQ : aeval z Q ≠ 0)
    (hi : IsIntegral ℤ ((aeval z Q) ^ k / (p : L)))
    (hB : (Q.map (algebraMap ℤ ℂ)).sum (fun _ x => ‖x‖) ≤ B) (hb : 1 ≤ B)
    (hW : Q.natDegree ≤ C * Module.finrank ℚ L)
    (hM : (∏ φ : L →+* ℂ, max 1 ‖φ z‖) ≤ B) :
    (p : ℝ) ≤ (B * B ^ C) ^ k := by
  have hbp : 0 < B := zero_lt_one.trans_le hb
  have hp' : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hl := one_le_prod_embeddings (div_ne_zero (pow_ne_zero k hQ) hp') hi
  simp only [map_div₀, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast,
    Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ,
    Embeddings.card] at hl
  rw [one_le_div (by positivity)] at hl
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (Module.finrank_pos (R := ℚ) (M := L)).ne').mp
  refine hl.trans ?_
  rw [← pow_mul, mul_comm k, pow_mul, mul_pow]
  refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_ k
  calc
    _ ≤ ∏ φ : L →+* ℂ, B * max 1 ‖φ z‖ ^ Q.natDegree := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun φ _ => ?_
      exact (norm_embedding_aeval_le φ z Q).trans
        (mul_le_mul_of_nonneg_right hB (by positivity))
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
        Finset.card_univ, Embeddings.card, ← pow_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ =>
        zero_le_one.trans (le_max_left _ _)) hM _).trans (pow_le_pow_right₀ hb hW)

end Schinzel
