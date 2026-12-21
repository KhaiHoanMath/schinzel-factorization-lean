module

public import Schinzel.GridEquation
public import Schinzel.FibreBranchSelection
public import Schinzel.CoverSpecialize
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The root and its displacement

The real part of the logarithm determines the radial displacement.
The bound on its imaginary part gives a displacement in angle of at
most one mesh interval. The strip between the two cuts is an injective
domain for the parameterization, including arbitrarily large radial shifts.
-/

noncomputable section
namespace Schinzel.Grid
open Polynomial Metric
open scoped Real
variable {B : ℕ} [NeZero B] {k : ZMod B} {g : ℂ → ℂ} {t : ℂ}

theorem fibreExp_inj_strip : Set.InjOn fibreExp {z : ℂ | z.re ∈ Set.Ioc 0 (2 * π)} := by
  have hb (z : ℂ) (hz : z.re ∈ Set.Ioc 0 (2 * π)) :
      -π < (z * Complex.I - π * Complex.I).im ∧
      (z * Complex.I - π * Complex.I).im ≤ π := by
    simp only [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re]
    exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  intro z hz u hu h
  have he : Complex.exp (z * Complex.I - π * Complex.I) =
      Complex.exp (u * Complex.I - π * Complex.I) := by
    rw [Complex.exp_sub, Complex.exp_sub, show Complex.exp (z * Complex.I) = Complex.exp (u * Complex.I) from h]
  have ha := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hb z hz).1 (hb z hz).2
    (hb u hu).1 (hb u hu).2 he
  exact mul_right_cancel₀ Complex.I_ne_zero (sub_left_inj.mp ha)

theorem fibreExp_ne_zero (t : ℂ) : fibreExp t ≠ 0 := Complex.exp_ne_zero _

theorem log_norm_fibreExp (t : ℂ) : Real.log ‖fibreExp t‖ = -t.im := by
  rw [fibreExp, Complex.norm_exp, Real.log_exp, Complex.mul_I_re]

omit [NeZero B] in
theorem GridEquation.log_norm (he : GridEquation k g t) :
    (B : ℝ) * Real.log ‖fibreExp t‖ = (g t).re := by
  have h := congrArg Complex.re he
  rw [log_norm_fibreExp]
  simpa [Complex.mul_re, Complex.mul_im, -ZMod.natCast_val] using h

theorem GridEquation.angle_turns (he : GridEquation k g t) (hi : |(g t).im| ≤ π + 1) :
    |t.re / (2 * π) - k.val / (B : ℝ)| ≤ 1 / B := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  have hp : 0 < 2 * π := by positivity
  have hs : t.re / (2 * π) - k.val / (B : ℝ) = (t.re - gridAngle k) / (2 * π) := by
    rw [gridAngle]
    field_simp
  rw [hs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (he.angle_bound hi).trans ?_
  rw [div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (by linarith only [Real.pi_gt_three]) hb.le

theorem fibreEval_power (B : ℕ) (F : Polynomial (ℂ[X])) (x : ℂ) :
    fibreEval F (x, x ^ B) = (planeSpecialize B F).eval x := by
  have h := eval₂_at_apply (p := F) (evalRingHom x) (X ^ B)
  rw [map_pow, coe_evalRingHom, eval_X] at h
  rw [fibreEval, eval_map]
  exact h

omit [NeZero B] in
theorem GridEquation.root {F : Polynomial (ℂ[X])} (he : GridEquation k g t)
    (hF : fibreEval F (fibreExp t, Complex.exp (g t)) = 0) :
    (planeSpecialize B F).IsRoot (fibreExp t) := by
  rw [IsRoot.def, ← fibreEval_power, show fibreExp t ^ B = _ from he.exponential]
  exact hF

end Schinzel.Grid
