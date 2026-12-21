module

public import Schinzel.FibreMahlerPoint
public import Mathlib.Analysis.Analytic.Polynomial

@[expose] public section

/-!
# Horizontal means in a logarithmic strip

Apply the unit-circle formula to P(r X), using the *highest* term
of P. Its coefficient is also among the coefficients controlled by
the height. This works at every radius, including circles containing
zeros of P.
-/

namespace Schinzel
open Polynomial Real
variable {P : ℂ[X]} {r U H : ℝ} {L : ℕ}

theorem circleAverage_log_polynomial (P : ℂ[X]) (r : ℝ) :
    circleAverage (fun x => log ‖P.eval x‖) 0 r =
      (P.comp (C (r : ℂ) * X)).logMahlerMeasure := by
  rw [circleAverage_eq_circleAverage_zero_one, logMahlerMeasure_def]
  simp only [eval_comp, eval_mul, eval_C, eval_X, add_zero]

theorem circleAverage_log_polynomial_leading (hp : P ≠ 0) (hr : 0 < r) :
    log ‖P.leadingCoeff‖ + P.natDegree * log r ≤
      circleAverage (fun x => log ‖P.eval x‖) 0 r := by
  let Q := P.comp (C (r : ℂ) * X)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hq : Q.leadingCoeff = P.leadingCoeff * (r : ℂ) ^ P.natDegree := by
    unfold Q
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X _ hr']; exact one_ne_zero),
      leadingCoeff_C_mul_X]
  have hc : Q.leadingCoeff ≠ 0 := hq.trans_ne
    (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ hr'))
  have h := log_le_log (norm_pos_iff.mpr hc) (leadingCoeff_le_mahlerMeasure Q)
  rw [hq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
    log_mul (norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hp)) (pow_ne_zero _ hr.ne'),
    log_pow] at h
  rw [circleAverage_log_polynomial, logMahlerMeasure_eq_log_MahlerMeasure]
  exact h

theorem circleAverage_log_polynomial_lower (hp : P ≠ 0) (hdeg : P.natDegree ≤ L)
    (hc : exp (-H) ≤ ‖P.leadingCoeff‖) (hu : 0 ≤ U) (hr : exp (-U) ≤ r) :
    -H - L * U ≤ circleAverage (fun x => log ‖P.eval x‖) 0 r := by
  have hr' := (exp_pos _).trans_le hr
  have hl := (le_log_iff_exp_le hr').mpr hr
  have hc' := (le_log_iff_exp_le (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp))).mpr hc
  refine le_trans ?_ (circleAverage_log_polynomial_leading hp hr')
  have h₁ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) P.natDegree)
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg) hu
  linarith only [h₁, h₂, hc']

/-- An integrable majorant for the sum of absolute logarithms. -/
noncomputable def fibreLogBound (G : Polynomial (ℂ[X])) (L : ℕ) (U : ℝ) (x : ℂ) : ℝ :=
  2 * (L * U) - log ‖G.leadingCoeff.eval x‖ - log ‖G.trailingCoeff.eval x‖

theorem circleIntegrable_log_polynomial (P : ℂ[X]) (r : ℝ) :
    CircleIntegrable (fun x => log ‖P.eval x‖) 0 r :=
  (analyticOnNhd_id.aeval_polynomial P).meromorphicOn.circleIntegrable_log_norm

theorem circleIntegrable_fibreLogBound (G : Polynomial (ℂ[X])) (L : ℕ) (U r : ℝ) :
    CircleIntegrable (fibreLogBound G L U) 0 r :=
  ((circleIntegrable_const _ _ _).sub (circleIntegrable_log_polynomial _ _)).sub
    (circleIntegrable_log_polynomial _ _)

theorem circleAverage_fibreLogBound {G : Polynomial (ℂ[X])}
    (hg : G ≠ 0) (hL : ∀ i, (G.coeff i).natDegree ≤ L)
    (hc : ∀ i j, (G.coeff i).coeff j ≠ 0 → exp (-H) ≤ ‖(G.coeff i).coeff j‖)
    (hu : 0 ≤ U) (hr : exp (-U) ≤ r) :
    circleAverage (fibreLogBound G L U) 0 r ≤ 4 * (L * U) + 2 * H := by
  have hmean (i : ℕ) (hi : G.coeff i ≠ 0) :=
    circleAverage_log_polynomial_lower hi (hL i)
      (hc i _ (leadingCoeff_ne_zero.mpr hi)) hu hr
  have hmax := hmean _ (leadingCoeff_ne_zero.mpr hg)
  have hmin := hmean _ (trailingCoeff_ne_zero.mpr hg)
  have h₁ := circleIntegrable_const (2 * (L * U)) 0 r
  have h₂ := circleIntegrable_log_polynomial G.leadingCoeff r
  have h₃ := circleIntegrable_log_polynomial G.trailingCoeff r
  have h₄ : CircleIntegrable (fun x => 2 * (L * U) - log ‖G.leadingCoeff.eval x‖) 0 r :=
    h₁.sub h₂
  unfold fibreLogBound
  rw [circleAverage_fun_sub h₄ h₃, circleAverage_fun_sub h₁ h₂, circleAverage_const]
  unfold leadingCoeff trailingCoeff
  linarith only [hmax, hmin]

end Schinzel
