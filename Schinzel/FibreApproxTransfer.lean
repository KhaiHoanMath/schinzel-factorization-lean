module

public import Schinzel.FibreApproxBarrier
public import Schinzel.FibreApproxLaurent

@[expose] public section

/-!
# From the real line to the indexed roots

The estimate is local at the real part of the target. Its hypotheses
use no smoothness across patch endpoints. A real approximation on one
interval of length 2/P is enough there.
-/

namespace Schinzel
open Metric Set

variable {P : ℕ} {p : Fin (2*P+1) → ℂ} {S : ℝ} {f : ℂ → ℂ}

theorem fibre_approx_transfer (hP : 0 < P) (hS : 0 ≤ S)
    (hlarge : 2 + 3 * Real.exp 1 ≤ Real.exp S)
    (hp : ∀ z : ℂ, ‖z‖ = 1 → ‖fibreLaurent p z‖ ≤ 3)
    (t : ℂ) (ht : P * |t.im| ≤ 1/8)
    (hf : DifferentiableOn ℂ f (closedBall (t.re : ℂ) (1/P)))
    (hb : ∀ z ∈ closedBall (t.re : ℂ) (1/P), ‖f z‖ ≤ 2)
    (hr : ∀ u : ℝ, |u-t.re| ≤ 1/P →
      ‖f u - fibreLaurent p (Complex.exp (u*Complex.I))‖ ≤ Real.exp (-(3*S))) :
    ‖f t - fibreLaurent p (Complex.exp (t*Complex.I))‖ ≤ Real.exp (-S) := by
  have hp₀ : 0 < (P : ℝ) := by positivity
  have hp₁ : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  let v (w : ℂ) := (t.re : ℂ) + w / P
  let D (w : ℂ) := f (v w) - fibreLaurent p (Complex.exp (v w * Complex.I))
  have hv (w : ℂ) (hw : ‖w‖ ≤ 1) : v w ∈ closedBall (t.re : ℂ) (1/P) := by
    rw [mem_closedBall, dist_eq_norm]
    unfold v
    rw [add_sub_cancel_left, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hw hp₀.le
  have hdist (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖v w - (t.re : ℂ)‖ ≤ 1/P := by
    rw [← dist_eq_norm]
    exact mem_closedBall.mp (hv w hw)
  have hv' : Differentiable ℂ v := by unfold v; fun_prop
  have hd : DifferentiableOn ℂ D (closedBall 0 1) :=
    (hf.comp hv'.differentiableOn (fun w hw => hv w (mem_closedBall_zero_iff.mp hw))).sub
      ((fibre_laurent_differentiable p).comp hv').differentiableOn
  have hfull (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖D w‖ ≤ Real.exp S := by
    have hi := (Complex.abs_im_le_norm _).trans (hdist w hw)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
    have he : P * |(v w).im| ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hp₀).mp hi
    refine (norm_sub_le _ _).trans ((add_le_add (hb _ (hv w hw))
      (fibre_laurent_growth hp (v w))).trans ?_)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr he) (by norm_num : (0:ℝ) ≤ 3))).trans hlarge
  have hreal (w : ℂ) (hw : ‖w‖ ≤ 1) (hi : w.im = 0) :
      ‖D w‖ ≤ Real.exp (-(3*S)) := by
    have he : ((v w).re : ℂ) = v w := by
      apply Complex.ext <;> simp [v, Complex.div_natCast_im, hi]
    have h := (Complex.abs_re_le_norm _).trans (hdist w hw)
    rw [Complex.sub_re, Complex.ofReal_re] at h
    simpa only [he] using hr (v w).re h
  let z := (t - (t.re : ℂ))*P
  have hz : ‖z‖ ≤ 1/8 := by
    have he : t - (t.re : ℂ) = t.im * Complex.I := by
      apply Complex.ext <;> simp
    unfold z
    rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, Complex.norm_natCast, mul_comm]
    exact ht
  have hvz : v z = t := by
    unfold v z
    rw [mul_div_cancel_right₀ _ hp₁, add_sub_cancel]
  have h := fibre_approx_disc hd hS hfull hreal hz
  unfold D at h
  rwa [hvz] at h

end Schinzel
