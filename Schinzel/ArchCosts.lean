module

public import Schinzel.ArchRegular

@[expose] public section

/-!
# Uniform numerical bounds for the two scales

Only a fourth power of log N is needed in the saving for the
cardinality, and a third power for the total cost. The coarse
assignment uses the extra saving from the period count.
-/

namespace Schinzel.Arch
open Real Finset

variable {ι : Type*} {t : ℕ} {V : Finset (Mark ι)}
variable {K Q C D d N : ℝ}

theorem period_saving (hQ : 1 ≤ Q) : exp (-(10*log Q)) * Q^4 ≤ 1 := by
  have hq := zero_lt_one.trans_le hQ
  apply (log_le_log_iff (by positivity) (by norm_num)).mp
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow,log_one]
  norm_num
  linarith only [log_nonneg hQ]

theorem coarse_saving (hK : 0 ≤ K) (hQ : 1 ≤ Q) (hC : 0 ≤ C)
    (hdeg : N ≤ D*d*Q^3) (hcount : (V.card:ℝ)*Q^4 ≤ K*N)
    (hw : (∑ R ∈ V, ‖R.chart.ℓ‖) ≤ K*N) (t : ℕ) :
    coarseCost V t C (10*log Q) * (30*t*(K*Q)) ≤
      90*t*K^2*D*zeroBound t C*d := by
  have hq := zero_lt_one.trans_le hQ
  have hwidth : (∑ R ∈ V, ‖R.chart.ℓ‖) * exp (-(10*log Q))*Q^4 ≤ K*N := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) (period_saving hQ)).trans hw
  have hcount' :
      ((∑ R ∈ V, (2*(‖R.chart.ℓ‖*exp (-(10*log Q)))+1)) * Q) ≤ 3*K*D*d := by
    apply le_of_mul_le_mul_right _ (pow_pos hq 3)
    rw [sum_add_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul,mul_one]
    linarith only [hcount,hwidth,mul_le_mul_of_nonneg_left hdeg hK]
  unfold coarseCost
  rw [← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right hcount'
    (show 0 ≤ (30:ℝ)*t*K*zeroBound t C from
      mul_nonneg (by positivity) (zeroBound_nonneg _ hC))]

theorem group_saving (hK : 0 ≤ K) (hQ : 1 ≤ Q) (hdeg : N ≤ D*d*Q^3)
    {T : ℝ} (hc : T*Q^3 ≤ K*N) : T ≤ K*D*d := by
  have hq := zero_lt_one.trans_le hQ
  apply le_of_mul_le_mul_right _ (pow_pos hq 3)
  linarith only [hc,mul_le_mul_of_nonneg_left hdeg hK]

noncomputable def finalConstant (t : ℕ) (C K D : ℝ) : ℝ :=
  localConstant t*K + 90*t*K^2*D*zeroBound t C + t*K*D

theorem finalConstant_pos (t : ℕ) (hC : 0 ≤ C) (hK : 0 < K) (hD : 0 ≤ D) :
    0 < finalConstant t C K D := by
  have hh := zeroBound_nonneg t hC
  unfold finalConstant localConstant
  positivity

end Schinzel.Arch
