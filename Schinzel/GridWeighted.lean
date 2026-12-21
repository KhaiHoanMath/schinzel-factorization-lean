module

public import Schinzel.GridConvolution
public import Schinzel.GridLevels

@[expose] public section

/-!
# Weighted circular convolution

The input weight need only dominate the output weight along nonzero
coefficients of the multiplier. This gives a uniform comparison even
when the lower end of the frequency window varies with the cover.
-/

noncomputable section
namespace Schinzel.Grid
open Finset

variable {B : ℕ} [NeZero B] {ι : Type*} {c : ZMod B → ℂ} {C : ℝ}

/-- Localize before applying Parseval. The ℓ² norm is paid just on T. -/
theorem circular_restricted (f : ZMod B → ℂ) (hc : ∀ k, ‖transform univ c k‖ ≤ C)
    (S : Finset ι) (r : ι → ZMod B) (hr : Set.InjOn r S) (T : Finset (ZMod B))
    (h : ∀ i ∈ S, ∀ l, c l ≠ 0 → r i + l ∈ T) :
    (∑ i ∈ S, ‖circular c f (r i)‖ ^ 2) ≤ C ^ 2 * ∑ j ∈ T, ‖f j‖ ^ 2 := by
  let g := fun j => if j ∈ T then f j else 0
  have he (i) (hi : i ∈ S) : circular c f (r i) = circular c g (r i) := by
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : c l = 0
    · rw [hl, zero_mul, zero_mul]
    · simp only [g, ite_eq_left (h i hi l hl)]
  have hg : (∑ j, ‖g j‖ ^ 2) = ∑ j ∈ T, ‖f j‖ ^ 2 := by
    rw [← sum_subset (subset_univ T) (f := fun j => ‖g j‖ ^ 2)
      (fun j _ hj => by simp [g, hj])]
    exact sum_congr rfl fun j hj => by simp only [g, ite_eq_left hj]
  calc
    _ = ∑ j ∈ S.image r, ‖circular c g j‖ ^ 2 := by
      rw [sum_image hr]
      exact sum_congr rfl fun i hi => by rw [he i hi]
    _ ≤ ∑ j, ‖circular c g j‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := by simpa only [hg] using circular_energy g hc

/-- A finite weighted ℓ² bound with no logarithmic loss. -/
theorem circular_weighted (f : ZMod B → ℂ) (hc : ∀ k, ‖transform univ c k‖ ≤ C)
    (S : Finset ι) (r : ι → ZMod B) (hr : Set.InjOn r S)
    (w : ι → ℝ) (v : ZMod B → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (h : ∀ i ∈ S, ∀ l, c l ≠ 0 → w i ≤ v (r i + l)) :
    (∑ i ∈ S, w i * ‖circular c f (r i)‖ ^ 2) ≤ C ^ 2 * ∑ j, v j * ‖f j‖ ^ 2 := by
  have hl := weighted_of_levels S univ w (fun i => ‖circular c f (r i)‖ ^ 2)
    v (fun j => C ^ 2 * ‖f j‖ ^ 2) (R := 0) (M := 0) le_rfl hw (fun j _ => hv j)
  simp only [ite_self, zero_add, zero_mul, mul_left_comm _ (C ^ 2), ← mul_sum] at hl
  apply hl
  intro t _
  apply circular_restricted _ hc _ _ (hr.mono (filter_subset _ _)) _
  intro i hi l hl'
  obtain ⟨hi, ht⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _, ht.trans (h i hi l hl')⟩

end Schinzel.Grid
