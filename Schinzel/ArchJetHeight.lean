module

public import Schinzel.ArchOrbitCost
public import Schinzel.ArchHeights

@[expose] public section

/-!
# Heights of the two derivative coefficients

The cost of the transverse derivative and of the leading binomial
jet is bounded in terms of the original terms and the logarithm of
the largest exponent. No separate height estimate for a derivative
is required.
-/

namespace Schinzel.Arch
open Real Finset FiniteJet

variable {H : ℝ} {m : ℤ} {k t : ℕ}

theorem norm_choose (hH : 0 ≤ H) (hm : ‖(m:ℂ)‖ ≤ exp H) (hk : k ≤ t) :
    ‖((Ring.choose m k:ℤ):ℂ)‖ ≤ (exp H * (1+t))^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := congrArg norm (Critical.choose_next (K := ℂ) m k)
    rw [norm_mul,norm_mul,Complex.norm_natCast] at he
    have hle : ‖(m:ℂ)-k‖ ≤ exp H * (1+t) := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_natCast,mul_add,mul_one]
      exact add_le_add hm ((Nat.cast_le.mpr (Nat.le_of_succ_le hk)).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp_iff.mpr hH)))
    refine le_trans (le_mul_of_one_le_left (norm_nonneg _)
      (show (1:ℝ) ≤ (↑(k+1:ℕ):ℝ) by exact_mod_cast Nat.succ_pos _)) ?_
    rw [he,pow_succ]
    exact mul_le_mul (ih (Nat.le_of_succ_le hk)) hle (norm_nonneg _) (by positivity)

theorem log_choose (hH : 0 ≤ H) (hm : ‖(m:ℂ)‖ ≤ exp H) (hk : k ≤ t) :
    log⁺ ‖(Ring.choose m k:ℤ)‖ ≤ t * (H + log (1+t)) := by
  have hh : 1 ≤ exp H * (1+t) :=
    one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr hH) (by simp)
  have hp : max 1 ‖(Ring.choose m k:ℤ)‖ ≤ (exp H * (1+t))^t := by
    refine max_le (one_le_pow₀ hh) (le_trans ?_ (pow_le_pow_right₀ hh hk))
    simpa only [Complex.norm_intCast,Int.norm_eq_abs] using norm_choose hH hm hk
  rw [posLog_eq_log_max_one (norm_nonneg _)]
  refine (log_le_log (lt_max_of_lt_left zero_lt_one) hp).trans ?_
  rw [log_pow,log_mul (by positivity) (by positivity),log_exp]

variable {K ι : Type*} [Field K] [NumberField K] {s : Finset ι}
variable {n : ι → ℤ} {c : ι → ℂ}

theorem Orbit.derivative_height (o : Orbit K s n c) (hH : 0 ≤ H)
    (hm : ∀ i ∈ s, ‖(o.m i:ℂ)‖ ≤ exp H) :
    pointHeight o.derivative ≤ log s.card + (∑ i ∈ s, pointHeight (o.v i)) + s.card*H := by
  refine height_sum_weighted o.v fun i hi => ?_
  rw [posLog_eq_log_max_one (norm_nonneg _)]
  apply (log_le_iff_le_exp (lt_max_of_lt_left zero_lt_one)).mpr
  exact max_le (one_le_exp_iff.mpr hH)
    (by simpa only [Complex.norm_intCast,Int.norm_eq_abs] using hm i hi)

theorem Orbit.jet_height (o : Orbit K s n c) (hH : 0 ≤ H)
    (hn : ∀ i ∈ s, ‖(n i:ℂ)‖ ≤ exp H) (hj : o.j ≤ s.card) :
    pointHeight (jet s n o.v o.j) ≤ log s.card + (∑ i ∈ s, pointHeight (o.v i)) +
      s.card * (s.card * (H + log (1+s.card))) := by
  exact height_sum_weighted o.v (e := fun i => Ring.choose (n i) o.j)
    fun i hi => log_choose hH (hn i hi) hj

end Schinzel.Arch
