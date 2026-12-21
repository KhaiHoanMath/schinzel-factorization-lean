module

public import Schinzel.IndexedPowers
public import Schinzel.PlaneDiscriminant
public import Schinzel.PlaneDegreeLower
public import Schinzel.PlaneSmallErrors
public import Schinzel.PlaneOmissions

@[expose] public section

/-!
# A discriminant criterion with explicit constants

Here Q is the largest order of a cyclic cover that needs to be tested.
We take powers of Q for the auxiliary scales.
-/

namespace Schinzel
open Polynomial Real

variable {K : Type*} [Field K] [NumberField K] {F G : Polynomial (K[X])}
    {H f : K[X]} {B L n d Q : ℕ} {U ε : ℝ}

set_option exponentiation.threshold 1100 in
structure PlaneRange (n B L Q : ℕ) : Prop where
  L_pos : 0 < L
  gap : L * Q^1000 ≤ B
  Q_min : 240 ≤ Q
  log_min : 16 * log 4 ≤ log Q
  volume : log (2 * (n:ℝ) * B) ≤ Q

private theorem half_power (h : 240 ≤ Q) : (Q:ℝ)^4 ≤ (Q:ℝ)^60 / 2 := by
  have hq : 240 ≤ (Q:ℝ) := by exact_mod_cast h
  have hr : 1 ≤ (Q:ℝ) := by linarith
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ Q) (by positivity)).trans
    (by rw [← pow_succ]; exact pow_le_pow_right₀ hr (by decide))

theorem PlaneRange.scale (R : PlaneRange n B L Q) (hn : 0 < n) (hb : 0 < B) :
    PlaneScale n B L Q (L*Q^300) ((Q:ℝ)^40) ((Q:ℝ)^60) ((Q:ℝ)^60/2) := by
  refine PlaneScale.of_powers hn R.L_pos R.gap R.Q_min R.log_min ?_
  have h : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q from le_trans (by decide) R.Q_min)
  refine ((log_le_log (by positivity) ?_).trans R.volume).trans
    ((le_self_pow₀ h (by decide)).trans (half_power R.Q_min))
  linarith only [show 0 ≤ (n:ℝ)*B by positivity]

theorem PlaneData.large_degree (D : PlaneData F G H B L n d)
    (hs : Squarefree H) (h0 : H.coeff 0 ≠ 0) (hd : 0 < d)
    (hx : ¬ Polynomial.C X ∣ F)
    (hc : ∀ j, 0 < j → j ≤ Q → Irreducible (bivariateLaurent (coverPoly (B%j) j F)))
    (R : PlaneRange n B L Q) (hU : 1 ≤ U) (hu : U ≤ log Q)
    (hh : (Module.finrank ℚ K : ℝ) * planeCoefficientHeight G ≤ U)
    (hD : (Module.finrank ℚ K : ℝ) *
      (d * log ((n:ℝ)*B) - discriminantHeight H + 2*d*planeCoefficientHeight G) ≤ d*U)
    (hε : 0 ≤ ε) (he : 73*10^12*U ≤ ε * log Q) :
    (1 - 70 * ε) * ((n:ℝ)*B) ≤ d := by
  by_cases hd' : d ≤ n*B
  · let _ : NeZero n := ⟨D.pos.ne'⟩
    let _ : NeZero B := ⟨(R.L_pos.trans D.gap).ne'⟩
    have S := R.scale D.pos (NeZero.pos B)
    have hN := D.degree_lower hs h0 hd S.Q_pos hD hu
    have hsize := plane_band_omissions R.gap R.Q_min hN
    have hinit := plane_initial_omissions D.pos R.L_pos R.gap R.Q_min
      (hu.trans (log_le_self (Nat.cast_nonneg _))) hN
    obtain ⟨T, ht⟩ := PlaneBudget.of_small_errors S hd' R.volume
      (by exact_mod_cast S.Q_pos) (zero_le_one.trans hU) (half_power R.Q_min)
      hU le_rfl hN hsize hinit hD
    refine (D.degree_of_discriminant hs h0 hd hx hc (zero_le_one.trans hU) hh S T hε ?_).1
    linarith only [ht, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d)]
  · refine le_trans (mul_le_of_le_one_left (by positivity) (by linarith)) ?_
    exact_mod_cast le_of_not_ge hd'

end Schinzel
