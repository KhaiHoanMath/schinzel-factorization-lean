module

public import Schinzel.FiniteOrbitIndicator

@[expose] public section

/-!
# Total multiplicity above a finite place

For a fixed prime of a residue field, use a generator of a power of
its ideal to test all embeddings at once. The product of the images
is a rational norm. After summing over the places of the comparison
field the resulting upper bound is precisely its degree.
-/

namespace Schinzel.FiniteContact
open Real NumberField Module Finset
open scoped Classical

variable {K L E : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field E] [CharZero E] [IsAlgClosed E]

private theorem product_norm (ψ : L →+* E) (x : K) :
    ψ (algebraMap ℚ L (Algebra.norm ℚ x)) = ∏ σ : K →+* E, σ x := by
  rw [ψ.map_rat_algebraMap, Algebra.norm_eq_prod_embeddings ℚ E]
  exact (Fintype.prod_equiv (RingHom.equivRatAlgHom K E) _ _ (fun _ ↦ rfl)).symm

theorem scale_sum (w : FinitePlace L → AbsoluteValue E ℝ) (ψ : L →+* E)
    (_hw : ∀ v, IsNonarchimedean (w v)) (he : ∀ v z, w v (ψ z) = v z)
    (p : FinitePlace L → (K →+* E) → FinitePlace K)
    (d : FinitePlace L → (K →+* E) → ℝ)
    (hs : ∀ v σ, Scaled σ (p v σ).val (w v) (d v σ))
    (S : Finset (FinitePlace L)) (T : FinitePlace L → Finset (K →+* E)) (q : FinitePlace K) :
    (∑ v ∈ S, ∑ σ ∈ T v with p v σ = q, d v σ) ≤ (finrank ℚ L:ℝ) := by
  obtain ⟨x,hx,hq,hu⟩ := indicator q
  have hx' : (x:K) ≠ 0 := by exact_mod_cast hx
  have hpos : 0 < -log (q x) := neg_pos.mpr (log_neg (q.val.pos hx') hq)
  apply le_of_mul_le_mul_right _ hpos
  refine le_trans ?_ (indicator_sum q S x hx hq hu)
  rw [sum_mul]
  refine sum_le_sum fun v _ ↦ ?_
  have hσ (σ : K →+* E) :
      -log (w v (σ x)) = d v σ * (-log ((p v σ) x)) := by
    rw [(hs v σ).scale, log_rpow ((p v σ).val.pos hx'), mul_neg, FinitePlace.coe_apply]
  have hn (σ : K →+* E) : w v (σ x) ≠ 0 := (w v).ne_zero_iff.mpr ((map_ne_zero σ).mpr hx')
  rw [← he, product_norm ψ, map_prod, log_prod (fun σ _ ↦ hn σ), ← sum_neg_distrib, sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ((T v).filter fun σ ↦ p v σ = q)) ?_)
  · refine sum_le_sum fun σ hσ' ↦ ?_
    rw [hσ, (mem_filter.mp hσ').2]
  · intro σ _ _
    rw [hσ]
    refine mul_nonneg (hs v σ).pos.le (neg_nonneg.mpr (log_nonpos ((p v σ).val.nonneg _) ?_))
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K (p v σ).maximalIdeal x

end Schinzel.FiniteContact
