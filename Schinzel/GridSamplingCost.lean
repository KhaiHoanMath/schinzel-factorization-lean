module

public import Schinzel.GridSamplingMotion
public import Schinzel.GridEquationRoot

@[expose] public section

/-!
# The total cost of moving the original points

For points within one mesh interval of the prescribed argument, the
angular term costs at most a constant per point. The remaining cost
is proportional to the sum of absolute logarithms of the moduli.
-/

namespace Schinzel.Grid
open Finset Real

variable {ι : Type*} {B q : ℕ} {M x y : ℝ}

theorem fibreExp_polar (t : ℂ) :
    fibreExp t = (‖fibreExp t‖ : ℂ) * unitTurn (t.re / (2 * π)) := by
  rw [fibreExp, Complex.norm_exp, Complex.ofReal_exp, unitTurn, ← Complex.exp_add]
  congr 1
  rw [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
  rw [mul_comm Complex.I, ← Complex.mul_I_im t]
  exact (Complex.re_add_im _).symm

theorem grid_shift_short (hB : 4 ≤ B) (h : |x - y| ≤ 1 / (B : ℝ)) :
    |x - y| ≤ 1/4 :=
  h.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hB))

theorem norm_turnVelocity (x y : ℝ) : ‖turnVelocity x y‖ = 2 * π * |x-y| := by
  rw [turnVelocity, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_sub_comm]

theorem motionCost_le (R : ℕ) (z : ℂ) {J : ℕ} (hM : 0 ≤ M)
    (hJ : (J : ℝ) ≤ 2 * M) (h : M * |x-y| ≤ 1) :
    motionCost J R M x y z ≤ 360 * (R : ℝ) * (2 * (2*π)^2 + M * |log ‖z‖|) := by
  have hs : M * ‖turnVelocity x y‖ ≤ 2 * π := by
    rw [norm_turnVelocity, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) h
  rw [motionCost, mul_assoc (360 * (R : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [pow_le_pow_left₀ (mul_nonneg hM (norm_nonneg _)) hs 2,
    mul_le_mul_of_nonneg_right hJ (mul_nonneg hM (sq_nonneg ‖turnVelocity x y‖))]

variable [NeZero B]

theorem grid_shift_scaled (q : ℕ) [NeZero q] (h : |x - y| ≤ 1 / (B : ℝ)) :
    ((B : ℝ)/q) * |x-y| ≤ 1 := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hB : 0 < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (B : ℝ) / q)).trans ?_
  rw [show (B : ℝ)/q * (1 / B) = 1 / q by field_simp]
  exact (div_le_one hq).mpr (by exact_mod_cast NeZero.pos q)


theorem motionCost_sum (q : ℕ) [NeZero q] (R : ℕ)
    (s : Finset ι) (x y : ι → ℝ) (z : ι → ℂ)
    (h : ∀ i ∈ s, |x i - y i| ≤ 1 / (B : ℝ)) :
    (∑ i ∈ s, motionCost (2*B/q) R ((B : ℝ)/q) (x i) (y i) (z i)) ≤
      360 * (R : ℝ) * (s.card * (2 * (2*π)^2) + (B : ℝ)/q * ∑ i ∈ s, |log ‖z i‖|) := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hJ : ((2*B/q : ℕ) : ℝ) ≤ 2 * ((B : ℝ)/q) := by
    rw [← mul_div_assoc, le_div_iff₀ hq]
    exact_mod_cast (Nat.div_mul_le_self (2*B) q)
  have hh (i : ι) (hi : i ∈ s) :=
    motionCost_le R (z i) (by positivity : 0 ≤ (B : ℝ)/q) hJ (grid_shift_scaled q (h i hi))
  refine (sum_le_sum hh).trans_eq ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]

end Schinzel.Grid
