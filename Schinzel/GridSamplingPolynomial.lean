module

public import Schinzel.GridSamplingIntegral

@[expose] public section

/-!
# The radial polynomial

The j-th coefficient is multiplied by r^(j−1). Integrating once
produces the desired reciprocal frequency. Integrating its squared
modulus gives 1/(2j−1), bounded by 1/j.
-/

noncomputable section
namespace Schinzel.Grid
open Finset MeasureTheory

variable {ι : Type*} {s : Finset ι} {x : ι → ℝ} {M : ℝ} {J R : ℕ}

def radialPoly (J : ℕ) (a : ℕ → ℂ) (x t : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 J, a j * ((t ^ (j-1) : ℝ) : ℂ) * unitTurn x ^ j

theorem continuous_radialPoly (J : ℕ) (a : ℕ → ℂ) (x : ℝ) :
    Continuous (radialPoly J a x) := by
  unfold radialPoly
  exact continuous_finsetSum _ fun j _ => by fun_prop

theorem radialPoly_integral (J : ℕ) (a : ℕ → ℂ) (x u : ℝ) :
    (∫ t in u..1, radialPoly J a x t) =
      ∑ j ∈ Icc 1 J, (a j / j) * (unitTurn x ^ j * ((1 - u ^ j : ℝ) : ℂ)) := by
  unfold radialPoly
  rw [intervalIntegral.integral_finsetSum (f := fun j t =>
    a j * ((t ^ (j-1) : ℝ) : ℂ) * unitTurn x ^ j) (fun _ _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine sum_congr rfl fun j hj => ?_
  have h : j - 1 + 1 = j := Nat.sub_add_cancel (mem_Icc.mp hj).1
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_pow, one_pow, ← Nat.cast_succ, h,
    show (j-1).succ = j from h, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

private theorem radialCoeff_integral (a : ℂ) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖a * ((t ^ n : ℝ) : ℂ)‖^2) ≤
      ‖a‖^2 / ((n+1 : ℕ) : ℝ) := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul]
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero, ← mul_div_assoc, mul_one, ← Nat.cast_succ]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (Nat.cast_le.mpr (by omega))

theorem radialPoly_integral_bound (ho : ArcOccupancy s x M R)
    (hs : ∀ i ∈ s, ∀ k ∈ s, |x i - x k| ≤ 1)
    (hM : 1 ≤ M) (hJ : (J : ℝ) ≤ 3 * M) (a : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, ‖radialPoly J a (x i) t‖^2) ≤
      360 * (R : ℝ) * M * ∑ j ∈ Icc 1 J, ‖a j‖^2 / j := by
  let f (j : ℕ) (t : ℝ) := ‖a j * ((t ^ (j-1) : ℝ) : ℂ)‖^2
  have hf (j : ℕ) : Continuous (f j) := by unfold f; fun_prop
  have hleft : Continuous (fun t => ∑ i ∈ s, ‖radialPoly J a (x i) t‖^2) :=
    continuous_finsetSum _ fun i _ => (continuous_radialPoly J a (x i)).norm.pow 2
  have hright : Continuous (fun t => 360 * (R : ℝ) * M * ∑ j ∈ Icc 1 J, f j t) :=
    continuous_const.mul (continuous_finsetSum (Icc 1 J) fun j _ => hf j)
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hleft.intervalIntegrable 0 1) (hright.intervalIntegrable 0 1)
    (fun t _ => sampling_nat ho hs hM hJ fun j => a j * ((t ^ (j-1) : ℝ) : ℂ))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (f := f) (fun j _ => (hf j).intervalIntegrable 0 1)] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (by positivity))
  exact (radialCoeff_integral (a j) (j-1)).trans_eq
    (by rw [Nat.sub_add_cancel (mem_Icc.mp hj).1])

end Schinzel.Grid
