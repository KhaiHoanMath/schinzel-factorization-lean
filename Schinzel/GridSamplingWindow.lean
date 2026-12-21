module

public import Schinzel.GridSamplingFejer

@[expose] public section

/-!
# Covering an integer frequency interval by differences

For every central value of b the differences a−b cover the entire
required interval while both a and b stay in the kernel window.
-/

namespace Schinzel.Grid
open Finset

private theorem window_le {T J : ℕ} (hT : 3 * J ≤ T) (f : ℤ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (T : ℝ) * (∑ j ∈ Icc (-(J : ℤ)) J, f j) ≤
      3 * ∑ b ∈ range T, ∑ a ∈ range T, f ((a : ℤ) - b) := by
  let U := Icc (-(J : ℤ)) J
  have hrow (b : ℕ) (hb : b ∈ Ico J (T - J)) :
      (∑ j ∈ U, f j) ≤ ∑ a ∈ range T, f ((a : ℤ) - b) := by
    obtain ⟨hl, hu⟩ := mem_Ico.mp hb
    let r := fun j : ℤ => ((b : ℤ) + j).toNat
    have he (j) (hj : j ∈ U) : (r j : ℤ) - b = j := by
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hj
      unfold r
      omega
    have hi : Set.InjOn r ↑U := by
      intro j hj k hk heq
      rw [← he j hj, ← he k hk, heq]
    have hs : U.image r ⊆ range T := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hj
      rw [mem_range]
      unfold r
      omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hf _))
    rw [sum_image hi]
    exact le_of_eq (sum_congr rfl fun j hj => by rw [he j hj])
  have hs : Ico J (T - J) ⊆ range T := by
    intro b hb
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hb).2 (Nat.sub_le ..))
  have hsum := (sum_le_sum hrow).trans (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => sum_nonneg fun _ _ => hf _))
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico] at hsum
  have hcard : (T : ℝ) ≤ 3 * ((T - J - J : ℕ) : ℝ) := by
    exact_mod_cast (show T ≤ 3 * (T - J - J) by omega)
  refine (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => hf _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

theorem sheetSum_window {ι : Type*} {s : Finset ι} {z : ι → ℂ} {T J : ℕ}
    (hz : ∀ i ∈ s, ‖z i‖ = 1) (c : ι → ℂ) {A : ℝ}
    (hA : ∀ i ∈ s, (∑ k ∈ s, fejer T (z i) (z k)) ≤ A) (hT : 3 * J ≤ T) :
    (T : ℝ) * (∑ j ∈ Icc (-(J : ℤ)) J, ‖sheetSum s z c j‖^2) ≤
      3 * (A * ∑ i ∈ s, ‖c i‖^2) :=
  (window_le hT _ (fun _ => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (fejer_bound hz c hA) (by norm_num))

end Schinzel.Grid
