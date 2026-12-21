module

public import Schinzel.GridSamplingRadial

@[expose] public section

/-!
# Weighted duality for displacement estimates

Multiply and divide the two factors by the square root of the
frequency. This is the converse direction to the duality argument
for the logarithmic energy.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Real

theorem energy_to_dual {J : ℕ} {e : ℕ → ℂ} {C : ℝ}
    (h : (∑ j ∈ Icc 1 J, ‖e j‖^2 / j) ≤ C) (a : ℕ → ℂ) :
    ‖∑ j ∈ Icc 1 J, a j * e j‖^2 ≤ C * ∑ j ∈ Icc 1 J, (j : ℝ) * ‖a j‖^2 := by
  let b (j : ℕ) := (√(j : ℝ) : ℂ) * a j
  let f (j : ℕ) := e j / (√(j : ℝ) : ℂ)
  have he (j : ℕ) (hj : j ∈ Icc 1 J) : a j * e j = b j * f j := by
    have hp : 0 < (j : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hj).1
    have hn : (√(j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
    unfold b f
    field_simp
  have h₁ (j : ℕ) : ‖b j‖^2 = (j : ℝ) * ‖a j‖^2 := by
    unfold b
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h₂ (j : ℕ) : ‖f j‖^2 = ‖e j‖^2 / j := by
    unfold f
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [sum_congr rfl he]
  refine (norm_sum_mul_sq _ b f).trans ?_
  simp_rw [h₁, h₂]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left h (sum_nonneg fun _ _ => by positivity)

theorem dual_add {J : ℕ} {e f g : ℕ → ℂ} {A B : ℝ}
    (he : ∀ j, e j = f j + g j)
    (hf : ∀ a : ℕ → ℂ, ‖∑ j ∈ Icc 1 J, a j * f j‖^2 ≤
      A * ∑ j ∈ Icc 1 J, (j : ℝ) * ‖a j‖^2)
    (hg : ∀ a : ℕ → ℂ, ‖∑ j ∈ Icc 1 J, a j * g j‖^2 ≤
      B * ∑ j ∈ Icc 1 J, (j : ℝ) * ‖a j‖^2)
    (a : ℕ → ℂ) : ‖∑ j ∈ Icc 1 J, a j * e j‖^2 ≤
      2 * (A+B) * ∑ j ∈ Icc 1 J, (j : ℝ) * ‖a j‖^2 := by
  simp_rw [he, mul_add, sum_add_distrib]
  have h (u v : ℂ) : ‖u + v‖^2 ≤ 2 * (‖u‖^2 + ‖v‖^2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2,
      sq_nonneg (‖u‖ - ‖v‖)]
  refine (h _ _).trans ?_
  linarith only [hf a, hg a]

end Schinzel.Grid
