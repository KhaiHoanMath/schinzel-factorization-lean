module

public import Schinzel.EvaluationGrid

@[expose] public section

/-!
# A circle bound implies a coefficient bound

It suffices to sample a Laurent polynomial at as many equally spaced
points as there are coefficients. This finite form of Parseval gives
the row bound used for the sheets without any limiting argument.
-/

namespace Schinzel
open Matrix

variable {m : ℕ} [NeZero m]

private theorem grid_samples_bound (p : Fin m → ℂ)
    (hp : ∀ j : Fin m, ‖∑ k : Fin m, p k * gridNode j ^ k.val‖ ≤ 3) :
    ∑ k, ‖p k‖ ^ 2 ≤ 9 := by
  let w := p ∘ (gridResidue m).symm
  have hw (k : Fin m) : w (gridResidue m k) = p k := by simp [w]
  have h (j : ZMod m) : ‖Grid.transform Finset.univ w j‖ ^ 2 ≤ 9 := by
    obtain ⟨i, rfl⟩ := (gridResidue m).surjective j
    rw [Grid.transform, ← (gridResidue m).sum_comp]
    simp_rw [hw, ← gridNode_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hp i) 2).trans (by norm_num)
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ = (m : ℝ) * ∑ i, ‖w i‖ ^ 2 := by
      rw [← (gridResidue m).sum_comp]
      simp_rw [hw]
    _ = _ := (Grid.parseval Finset.univ w).symm
    _ ≤ ∑ _ : ZMod m, (9 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- The coefficient estimate for powers in [-P,P]. -/
theorem laurent_coeff_bound {P : ℕ} (p : Fin (2*P+1) → ℂ)
    (hp : ∀ z : ℂ, ‖z‖ = 1 →
      ‖∑ k, p k * z ^ ((k.val : ℤ) - P)‖ ≤ 3) :
    ∑ k, ‖p k‖ ^ 2 ≤ 9 := by
  apply grid_samples_bound
  intro j
  have hn := norm_gridNode j
  have hz : gridNode j ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have he : (∑ k, p k * gridNode j ^ ((k.val : ℤ) - P)) * gridNode j ^ P =
      ∑ k, p k * gridNode j ^ k.val := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← zpow_natCast (gridNode j) P, ← zpow_add₀ hz, sub_add_cancel, zpow_natCast]
  rw [← he, norm_mul, norm_pow, hn, one_pow, mul_one]
  exact hp _ hn

end Schinzel
