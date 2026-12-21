module

public import Schinzel.GridEquationIndex
public import Schinzel.FibreApproxTransfer

@[expose] public section

/-!
# Fourier transfer at the assigned roots

The initial disc for the contraction has radius η. The equation
itself gives the sharper radial estimate (M + π + 1)/B. This permits
the use of the unit-disc barrier at bandwidth P, while an interval
of length 2/P around the real part stays inside the untapered window.
-/

namespace Schinzel.Grid
open Real Metric Polynomial

variable {J K B n P : ℕ} {F : Polynomial (ℂ[X])} {b : ℕ → ℕ} {d e η r w M : ℝ}
    {g : Fin J × Fin K → Fin n → ℂ → ℂ}
    {S : Finset (Fin n × ZMod B)} {p : S → Fin J × Fin K} {t : S → ℂ}

theorem GridAssignment.inner_window (h : GridAssignment F b d e η η g S p t)
    (a : S) (x : ℝ) (hx : |x - (t a).re| ≤ η) :
    x ∈ patchInterior d e (η/2) (p a) := by
  have hdist := mem_closedBall.mp (h.near a)
  rw [dist_eq_norm] at hdist
  have h₁ := (Complex.abs_re_le_norm _).trans hdist
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h₁
  have h₂ := abs_le.mp hx
  exact ⟨by linarith only [h₁.1, h₂.1, (h.interior a).1],
    by linarith only [h₁.2, h₂.2, (h.interior a).2]⟩

theorem GridAssignment.radial_bound (h : GridAssignment F b d e η η g S p t)
    (hlog : PatchLogs F b d e r w M g) (hη : 0 ≤ η) (hr : e / 2 + η ≤ r) (a : S) :
    (B:ℝ) * |(t a).im| ≤ M + π + 1 := by
  have hdisc := gridDisc_subset hr hη (h.interior a) (h.near a)
  have hb := (hlog.bounds _ _ hdisc _ (h.present a)).2.2.1
  have he := congrArg abs (h.equation a).log_norm
  rw [log_norm_fibreExp, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg B)] at he
  exact he.trans_le ((Complex.abs_re_le_norm _).trans hb)

variable [NeZero B]

theorem GridAssignment.fourier_transfer (h : GridAssignment F b d e η η g S p t)
    (hlog : PatchLogs F b d e r w M g) (hr : e / 2 + η ≤ r)
    {q : Fin (2*P+1) → ℂ} {f : ℂ → ℂ} {A : ℝ}
    (hP : 0 < P) (hmargin : 1 / (P:ℝ) ≤ η)
    (hsize : 8 * P * (M + π + 1) ≤ B)
    (hA : 0 ≤ A) (hlarge : 2 + 3 * exp 1 ≤ exp A)
    (hq : ∀ z : ℂ, ‖z‖ = 1 → ‖fibreLaurent q z‖ ≤ 3) (a : S)
    (hf : DifferentiableOn ℂ f (closedBall (patchCenter d e (p a)) r))
    (hb : ∀ z ∈ closedBall (patchCenter d e (p a)) r, ‖f z‖ ≤ 2)
    (hreal : ∀ x ∈ patchInterior d e (η/2) (p a),
      ‖f x - fibreLaurent q (fibreExp x)‖ ≤ exp (-(3*A))) :
    ‖f (t a) - fibreLaurent q (fibreExp (t a))‖ ≤ exp (-A) := by
  have hη := (by positivity : (0:ℝ) ≤ 1 / (P:ℝ)).trans hmargin
  have him : P * |(t a).im| ≤ 1/8 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos B) : (0:ℝ) < B)
    have hmul := mul_le_mul_of_nonneg_left (h.radial_bound hlog hη hr a)
      (Nat.cast_nonneg (α := ℝ) P)
    linarith only [hmul, hsize]
  have hcent : dist ((t a).re : ℂ) (patchCenter d e (p a)) ≤ e/2 := by
    have hx := h.inner_window a (t a).re (by simpa)
    rw [patchCenter, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_le]
    exact ⟨by linarith only [hx.1,hη], by linarith only [hx.2,hη]⟩
  have hsub : closedBall ((t a).re : ℂ) (1/P) ⊆ closedBall (patchCenter d e (p a)) r := by
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z ((t a).re : ℂ) _).trans
      ((add_le_add (mem_closedBall.mp hz) hcent).trans (by linarith only [hmargin,hr])))
  exact fibre_approx_transfer hP hA hlarge hq (t a) him (hf.mono hsub)
    (fun z hz => hb z (hsub hz))
    (fun x hx => hreal x (h.inner_window a x (hx.trans hmargin)))

end Schinzel.Grid
