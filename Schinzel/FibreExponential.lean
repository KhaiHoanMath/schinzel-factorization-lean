module

public import Schinzel.GridEquationCover
public import Schinzel.GridEquationPatch
public import Schinzel.FibrePatchScales
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The analytic factor on each patch

In the branch exponential, the coefficient of the real part of the
logarithm lies in [0,1]. The term from the remainder B mod q and the
powers of x together cost at most exp((q+L)|Im z|).
-/

namespace Schinzel.Grid
open Metric Real
variable {L B q : ℕ} {z : ℂ} {M w u η : ℝ}

private theorem branchExponent_re_le (B : ℕ) [NeZero q] (b : ZMod q) (g : ℂ → ℂ) (z : ℂ) :
    (branchExponent B b g z).re ≤ max 0 (g z).re + q * |z.im| := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hb : (b.val : ℝ) / q ≤ 1 := (div_le_one hq).mpr (Nat.cast_le.mpr b.val_lt.le)
  have ha : ((B % q : ℕ) : ℝ) ≤ q := Nat.cast_le.mpr (Nat.mod_lt _ (NeZero.pos q)).le
  have he : (branchExponent B b g z).re =
      (b.val : ℝ) / q * ((g z).re + ((B % q : ℕ) : ℝ) * z.im) := by
    have hi : ((q : ℂ))⁻¹ = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [branchExponent, div_eq_mul_inv, hi]
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im]
    ring
  rw [he]
  have hrem : ((B % q : ℕ) : ℝ) * z.im ≤ q * |z.im| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (add_le_add (le_max_right 0 (g z).re) hrem)
    (div_nonneg (Nat.cast_nonneg b.val) hq.le)).trans ?_
  exact mul_le_of_le_one_left (add_nonneg (le_max_left ..)
    (mul_nonneg hq.le (abs_nonneg _))) hb

theorem branchExponent_bound (B : ℕ) [NeZero q] (b : ZMod q) (g : ℂ → ℂ) {z : ℂ} {L : ℕ}
    (h : ((L : ℝ) + q) * |z.im| ≤ Real.log 2) :
    ‖Complex.exp (branchExponent B b g z)‖ * (max 1 ‖fibreExp z‖) ^ L ≤
      2 * max 1 ‖Complex.exp (g z)‖ := by
  have hx : max 1 ‖fibreExp z‖ ≤ exp |z.im| := by
    rw [fibreExp, Complex.norm_exp, Complex.mul_I_re]
    exact max_le (one_le_exp (abs_nonneg _)) (exp_le_exp.mpr (neg_le_abs _))
  rw [Complex.norm_exp, Complex.norm_exp]
  have hy : max 1 (exp (g z).re) = exp (max 0 (g z).re) := by
    rcases le_total 0 (g z).re with h|h
    · rw [max_eq_right h, max_eq_right (one_le_exp h)]
    · rw [max_eq_left h, max_eq_left (exp_le_one_iff.mpr h), exp_zero]
  rw [hy]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) hx L) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_add]
  calc
    _ ≤ exp (log 2 + max 0 (g z).re) := by
      apply exp_le_exp.mpr
      linarith only [h, branchExponent_re_le B b g z]
    _ = _ := by rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]

/-- The oscillation estimate from the logarithmic construction already
controls all orders q up to LM on the full patch disc. -/
theorem PatchScales.exponential_small {J K : ℕ} {d e : ℝ} {p : Fin J × Fin K}
    (hs : PatchScales L B M w u η) (hq : (q : ℝ) ≤ L * M)
    (hz : z ∈ closedBall (patchCenter d e p) (3*u)) :
    ((L : ℝ) + q) * |z.im| ≤ Real.log 2 := by
  have him : |z.im| ≤ 3*u := by
    have h := mem_closedBall.mp hz
    rw [dist_eq_norm] at h
    simpa only [patchCenter, Complex.sub_im, Complex.ofReal_im, sub_zero]
      using (Complex.abs_im_le_norm _).trans h
  have hL : (L : ℝ) ≤ L * M := le_mul_of_one_le_right (Nat.cast_nonneg _) hs.one_le
  have hscale : 4 * (3*u) ≤ w := by
    linarith only [hs.oscillation, mul_le_mul_of_nonneg_right hs.one_le hs.patch_pos.le]
  have hM := zero_lt_one.trans_le hs.one_le
  calc
    _ ≤ (L*M + L*M) * (3*u) := mul_le_mul (add_le_add hL hq) him (abs_nonneg _) (by positivity)
    _ ≤ 1/2 := by
      linarith only [mul_le_mul_of_nonneg_left hscale
        (mul_nonneg (Nat.cast_nonneg L) hM.le), hs.weight]
    _ ≤ _ := by linarith only [Real.log_two_gt_d9]

end Schinzel.Grid
