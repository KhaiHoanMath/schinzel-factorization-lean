module

public import Schinzel.FiniteOrbitScale

@[expose] public section

/-!
# Summing a nonnegative charge over the embeddings

Collect the selected embeddings according to their restriction to
the residue field. The sum of the scaling exponents bounds the cost
at each distinct restricted place.
-/

namespace Schinzel.FiniteContact
open Real NumberField Module Finset
open scoped Classical

variable {K L E : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field E] [CharZero E] [IsAlgClosed E]

theorem scale_sum_mul (w : FinitePlace L → AbsoluteValue E ℝ) (ψ : L →+* E)
    (hw : ∀ v, IsNonarchimedean (w v)) (he : ∀ v z, w v (ψ z) = v z)
    (p : FinitePlace L → (K →+* E) → FinitePlace K)
    (d : FinitePlace L → (K →+* E) → ℝ)
    (hs : ∀ v σ, Scaled σ (p v σ).val (w v) (d v σ))
    (S : Finset (FinitePlace L)) (T : FinitePlace L → Finset (K →+* E))
    (f : FinitePlace K → ℝ) (hf : ∀ q, 0 ≤ f q) :
    (∑ v ∈ S, ∑ σ ∈ T v, d v σ * f (p v σ)) ≤
      (finrank ℚ L:ℝ) * ∑ q ∈ S.biUnion (fun v ↦ (T v).image (p v)), f q := by
  let U := S.biUnion (fun v ↦ (T v).image (p v))
  have h (v) (hv : v ∈ S) (σ) (hσ : σ ∈ T v) : p v σ ∈ U :=
    mem_biUnion.mpr ⟨v,hv,mem_image_of_mem _ hσ⟩
  rw [mul_sum]
  calc
    _ = ∑ v ∈ S, ∑ q ∈ U, ∑ σ ∈ T v with p v σ = q, d v σ * f (p v σ) := by
      exact sum_congr rfl fun v hv ↦ (sum_fiberwise_of_maps_to (h v hv) _).symm
    _ = ∑ q ∈ U, (∑ v ∈ S, ∑ σ ∈ T v with p v σ = q, d v σ) * f q := by
      rw [sum_comm]
      refine sum_congr rfl fun q _ ↦ ?_
      simp_rw [sum_mul]
      refine sum_congr rfl fun v _ ↦ sum_congr rfl fun σ hσ ↦ ?_
      rw [(mem_filter.mp hσ).2]
    _ ≤ _ := sum_le_sum fun q _ ↦
      mul_le_mul_of_nonneg_right (scale_sum w ψ hw he p d hs S T q) (hf q)

end Schinzel.FiniteContact
