module

public import Schinzel.IndexedBudget
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# A uniform bound for the error in the plane degree estimate

Put U = d D, where D ≥ 1 measures the discriminant loss per root.
The number of missing columns and the cost of extending the range
of powers are each at most d/Q². Charging the logarithmic losses at
scale Q still gives a bound proportional to U. In particular the
same bound works simultaneously on every cover of order at most Q.
-/

namespace Schinzel.PlaneBudget
open Polynomial Real Grid

private theorem samplingFactor_bound : samplingFactor ≤ 10^10 := by
  have he : exp (6 : ℝ) ≤ (3 : ℝ)^6 := by
    have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 6
    rwa [← exp_nat_mul, Nat.cast_ofNat, mul_one] at h
  have hp := pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2
  unfold samplingFactor
  linarith only [he, hp]

private theorem phase_bound {u d Q : ℝ} (hQ : 1 ≤ Q) (hd : 0 ≤ d) (hu : d ≤ u) :
    d * Q ≤ Q^35 * (10^12 * u) := by
  have h : Q ≤ Q^35 := by
    simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ 35 by decide)
  have hs : d ≤ 10^12 * u := by linarith only [hd, hu]
  rw [mul_comm d]
  exact mul_le_mul h hs hd ((zero_le_one.trans hQ).trans h)

private theorem correction_bound {u d Q R Y : ℝ} (hu : 0 ≤ u) (hd : d ≤ u)
    (hR : R*Q^2 = d + 10*u) (hY : Y*Q^2 ≤ d) :
    Q^2 * (720 * (R + 3 * (Y + R))) ≤ 10^12 * u := by
  linarith only [hu, hd, hR, hY]

private theorem log_cost_bound {u d Q R Y C z : ℝ}
    (hQ : 1 ≤ Q) (hd : 0 ≤ d) (hu : d ≤ u) (hC : d*C ≤ u)
    (hr : 0 ≤ R) (hy : 0 ≤ Y) (hR : R*Q^2 = d + 10*u) (hY : Y*Q^2 ≤ d)
    (hz : z ≤ Q) :
    10*u + d * log 9 + 4 * d * C + (2*Y + R) * z ≤ 100*u := by
  have h₁ : z ≤ Q^2 := hz.trans (le_self_pow₀ hQ (by decide))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*Y + R)
  have h₃ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)) hd
  linarith only [hd, hu, hC, hR, hY, h₂, h₃]

variable {K : Type*} [Field K] [NumberField K] {G : Polynomial (K[X])} {H : K[X]}
  {B L n d Q P : ℕ} [NeZero B] [NeZero n] {M C₀ A τ Dstar : ℝ}

/-- All the numerical inequalities in the degree estimate follow
from a bound on the discriminant loss together with the two cardinality
estimates at scale d/Q². -/
theorem of_small_errors (S : PlaneScale n B L Q P M A τ)
    (hd : d ≤ n*B) (hlog : log (2*(n : ℝ)*B) ≤ Q) (hQ : (1 : ℝ) ≤ Q)
    (hC : 0 ≤ C₀) (hτ : (Q : ℝ)^4 ≤ τ)
    (hD : 1 ≤ Dstar) (hC' : C₀ ≤ Dstar) (hphase : (n : ℝ)*B ≤ d*(Q : ℝ))
    (hsize : 2*(n : ℝ)*Q*P*(Q : ℝ)^2 ≤ d)
    (hinit : (n*(Q : ℝ)*(4*(L+Q+1)+1) +
      patchLossConstant C₀ * (1/M) * n * B + 2*L) * (Q : ℝ)^2 ≤ d)
    (hloss : (Module.finrank ℚ K : ℝ) *
      (d * log ((n : ℝ)*B) - discriminantHeight H + 2*d*planeCoefficientHeight G) ≤ d*Dstar) :
    ∃ T : PlaneBudget G H n B L d Q P M C₀ τ, T.Δ ≤ 10^12 * d * Dstar := by
  let u := (d : ℝ)*Dstar
  let X := (d : ℝ)/(Q : ℝ)^2
  let R := X + 10*u/(Q : ℝ)^2
  let Y := 2*(n : ℝ)*Q*P
  have hq : (0 : ℝ) < Q := Nat.cast_pos.mpr S.Q_pos
  have hq₂ : (0 : ℝ) < (Q : ℝ)^2 := by positivity
  have hq₁ : (1 : ℝ) ≤ (Q : ℝ)^2 := one_le_pow₀ hQ
  have hd₀ : (0 : ℝ) < d := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hb : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
    exact pos_of_mul_pos_left ((mul_pos hn hb).trans_le hphase) hq.le
  have hu : (d : ℝ) ≤ u := le_mul_of_one_le_right hd₀.le hD
  have hu₀ : 0 ≤ u := mul_nonneg hd₀.le (hC.trans hC')
  have hx : 0 ≤ X := div_nonneg hd₀.le hq₂.le
  have hx' : X*(Q : ℝ)^2 = d := div_mul_cancel₀ _ hq₂.ne'
  have hr : 0 ≤ R := add_nonneg hx (by positivity)
  have hr' : R*(Q : ℝ)^2 = d + 10*u := by
    unfold R
    rw [add_mul, hx', div_mul_cancel₀ _ hq₂.ne']
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hc : (d : ℝ)*C₀ ≤ u := mul_le_mul_of_nonneg_left hC' hd₀.le
  refine ⟨⟨X, 10*u, R, 100*u, 720*(R+3*(Y+R)), 10^12*u,
    (le_div_iff₀ hq₂).mpr hinit, ?_, hr, ?_, le_rfl, ?_, ?_, ?_, ?_,
    hphase.trans (phase_bound hQ hd₀.le hu), correction_bound hu₀ hu hr' hsize⟩, ?_⟩
  · have hdl : log d ≤ (Q : ℝ)^2 := by
      have hd' : (d : ℝ) ≤ n*(B : ℝ) := by exact_mod_cast hd
      have hd'' : (d : ℝ) ≤ 2*(n : ℝ)*B := by linarith only [hd', hd₀]
      exact ((log_le_log hd₀ hd'').trans hlog).trans (le_self_pow₀ hQ (by decide))
    have he := (mul_le_mul_of_nonneg_left hdl hx).trans_eq hx'
    have hf := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)) hd₀.le
    linarith only [he, hf, hd₀, hu, hloss]
  · have hqτ := (pow_le_pow_right₀ hQ (show 2 ≤ 4 by decide)).trans hτ
    have hm : 0 ≤ R - X := by unfold R; simp only [add_sub_cancel_left]; positivity
    linarith only [mul_le_mul_of_nonneg_left hqτ hm, hx', hr', hu₀]
  · have hm : Y ≤ d := (le_mul_of_one_le_right hy hq₁).trans hsize
    change (d : ℝ) + Y ≤ 100*u
    linarith only [hd₀, hu, hm]
  · exact log_cost_bound hQ hd₀.le hu hc hr hy hr' hsize hlog
  · linarith only [hc, hu₀]
  · linarith only [mul_le_mul_of_nonneg_right samplingFactor_bound hu₀, hu₀]
  · change 10^12*u ≤ 10^12*d*Dstar
    rw [mul_assoc]

end Schinzel.PlaneBudget
