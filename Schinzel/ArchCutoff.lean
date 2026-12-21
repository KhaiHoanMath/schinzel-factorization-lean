module

public import Schinzel.ArchConstruction

@[expose] public section

/-!
# A polylogarithmic row cutoff
-/

namespace Schinzel.Arch
open Real Filter

variable {m d : ℕ} {K X Q : ℝ}

noncomputable def cutoff (N d : ℕ) : ℕ := ⌈(log N)^d⌉₊

private theorem short_power (m d : ℕ) (hQ : 1 ≤ Q) :
    (shortLimit m ⌈Q^d⌉₊:ℝ) ≤ (2*((m+1:ℕ)*2+1:ℝ)^m)*Q^(d*m) := by
  have hq : 0 ≤ Q := zero_le_one.trans hQ
  have hp : 1 ≤ Q^d := one_le_pow₀ hQ
  have hc : (⌈Q^d⌉₊:ℝ) < Q^d+1 := Nat.ceil_lt_add_one (by positivity)
  have hl : (⌈Q^d⌉₊:ℝ) ≤ 2*Q^d := by linarith
  have hh : ((m+1:ℕ):ℝ)*⌈Q^d⌉₊ + 1 ≤ ((m+1:ℕ)*2+1:ℝ)*Q^d := by
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity)) hp
  rw [shortLimit,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,pow_mul,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) (by positivity)

theorem eventually_short (m d : ℕ) (hX : 0 ≤ X) (hK : (↑(d*m+1:ℕ):ℝ) ≤ K) :
    ∀ᶠ N : ℕ in atTop, X*shortLimit m (cutoff N d) < exp (K*log (log N)) := by
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_gt_atTop (X*(2*((m+1:ℕ)*2+1:ℝ)^m)))] with N hN hN'
  have hp := zero_lt_one.trans_le hN
  refine lt_of_lt_of_le ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK (log_nonneg hN)))
  rw [exp_nat_mul,exp_log hp,pow_succ]
  refine (mul_le_mul_of_nonneg_left (short_power m d hN) hX).trans_lt ?_
  rw [← mul_assoc,mul_comm _ (log N)]
  exact mul_lt_mul_of_pos_right hN' (pow_pos hp _)

theorem eventually_linear (X : ℝ) (hK : 2 ≤ K) :
    ∀ᶠ N : ℕ in atTop, X*N ≤ exp (K*log N) := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop X)] with N hN hN'
  have hp := zero_lt_one.trans_le hN
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK (log_nonneg hN)))
  rw [two_mul,exp_add,exp_log hp]
  exact mul_le_mul_of_nonneg_right hN' hp.le

end Schinzel.Arch
