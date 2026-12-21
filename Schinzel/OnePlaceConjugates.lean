module

public import Schinzel.CoverRootHeight
public import Schinzel.CoverRootHeightBase

@[expose] public section

/-!
# Absolute logarithms at one embedding

The images of a complete set of conjugates remain unchanged when the
embedding varies over a fixed embedding of the base field. Averaging
over these extensions costs the degree of the base field.
-/

noncomputable section
namespace Schinzel
open Polynomial NumberField Real

variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

theorem embeddings_posLog_le (x : E) :
    (∑ σ : E →+* ℂ, log⁺ ‖σ x‖) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq, infinitePlace_sum (fun w => log⁺ (w x))]
  exact le_add_of_nonneg_right (finsum_nonneg fun _ => posLog_nonneg)

theorem embeddings_abs_log_le (x : E) :
    (∑ σ : E →+* ℂ, |log ‖σ x‖|) ≤ 2 * (Module.finrank ℚ E : ℝ) * pointHeight x := by
  have h := add_le_add (embeddings_posLog_le x) (embeddings_posLog_le x⁻¹)
  simp only [map_inv₀, norm_inv, Height.logHeight₁_inv] at h
  simp only [abs_log_eq_posLog_add_posLog_inv, Finset.sum_add_distrib]
  rw [pointHeight, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),
    two_mul]
  exact h

/-- The finite set may be a union of several orbits. The field E need
not be normal over K. -/
theorem conjugates_abs_log_le (K : Type*) [Field K] [NumberField K] [Algebra K E]
    (z : ι → E) (hz : Function.Injective z) (s : Finset ι) (φ : E →+* ℂ)
    (hs : ∀ ψ : E →+* ℂ, ψ.comp (algebraMap K E) = φ.comp (algebraMap K E) →
      ∀ i ∈ s, ∃ j ∈ s, ψ (z j) = φ (z i)) :
    (∑ i ∈ s, |log ‖φ (z i)‖|) ≤
      2 * (Module.finrank ℚ K : ℝ) * ∑ i ∈ s, pointHeight (z i) := by
  classical
  let S := Finset.univ.filter fun ψ : E →+* ℂ =>
    ψ.comp (algebraMap K E) = φ.comp (algebraMap K E)
  have hi (ψ : E →+* ℂ) : (∑ i ∈ s, |log ‖ψ (z i)‖|) =
      ∑ x ∈ s.image (ψ ∘ z), |log ‖x‖| :=
    by rw [Finset.sum_image (ψ.injective.comp hz).injOn]; rfl
  have h (ψ : E →+* ℂ) (hψ : ψ ∈ S) : (∑ i ∈ s, |log ‖φ (z i)‖|) ≤
      ∑ i ∈ s, |log ‖ψ (z i)‖| := by
    rw [hi φ, hi ψ]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro c hc
    obtain ⟨i, hsi, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image.mpr (hs ψ (Finset.mem_filter.mp hψ).2 i hsi)
  have hsum := (Finset.sum_le_sum h).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hcard : S.card = Module.finrank K E := extensions_card E _
  rw [Finset.sum_const, nsmul_eq_mul, hcard, Finset.sum_comm] at hsum
  have htotal := hsum.trans (Finset.sum_le_sum fun i _ => embeddings_abs_log_le (z i))
  rw [← Finset.mul_sum, ← Module.finrank_mul_finrank ℚ K E, Nat.cast_mul] at htotal
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Module.finrank_pos :
    0 < (Module.finrank K E : ℝ))
  exact htotal.trans_eq (by ring)

end Schinzel
