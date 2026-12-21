module

public import Schinzel.ArchLift

@[expose] public section

/-!
# The transverse linear term at a critical point

At a critical point with S = exp ξ close to one, specialize S to one
and expand the resulting expression in ξ. The explicit remainder
shows that the derivative times |S-1| controls the new value.
-/

namespace Schinzel.Arch
open Finset

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ}
variable {R : Mark ι} {ξ : ℂ} {M : ℝ}

theorem Mark.reverse_coeff (R : Mark ι) (n : ι → ℤ) (c : ι → ℂ)
    (hS : R.S = Complex.exp ξ) (i : ι) :
    terms n c R.T i = R.coeff n c i * Complex.exp (-(R.chart.m i * ξ)) := by
  rw [Mark.coeff,hS,← Complex.exp_int_mul,mul_assoc,← Complex.exp_add,
    add_neg_cancel,Complex.exp_zero,mul_one]

theorem Mark.remainder (h0 : ∑ i ∈ s, R.coeff n c i = 0) (hS : R.S = Complex.exp ξ)
    (hm : ∀ i ∈ s, ‖(R.chart.m i:ℂ)‖ ≤ M) (hs : M*‖ξ‖ ≤ 1) :
    ‖(∑ i ∈ s, terms n c R.T i) + R.transverse s n c * ξ‖ ≤
      (∑ i ∈ s, ‖R.coeff n c i‖) * (M * ‖ξ‖)^2 := by
  have he : (∑ i ∈ s, terms n c R.T i) + R.transverse s n c * ξ =
      ∑ i ∈ s, R.coeff n c i * (Complex.exp (-(R.chart.m i * ξ)) - 1 - -(R.chart.m i * ξ)) := by
    rw [← sub_zero (∑ i ∈ s, terms n c R.T i),← h0,Mark.transverse,sum_mul,
      ← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [R.reverse_coeff n c hS]; ring
  rw [he,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i hi => ?_))
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h : ‖-(R.chart.m i * ξ)‖ ≤ M * ‖ξ‖ := by
    rw [norm_neg,norm_mul]
    exact mul_le_mul_of_nonneg_right (hm i hi) (norm_nonneg _)
  exact (Complex.norm_exp_sub_one_sub_id_le (h.trans hs)).trans
    (pow_le_pow_left₀ (norm_nonneg _) h _)

theorem Mark.value_lower (hc : R.Critical s n c) (hS : R.S = Complex.exp ξ)
    (hm : ∀ i ∈ s, ‖(R.chart.m i:ℂ)‖ ≤ M) (hs : M*‖ξ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1/4)
    (herr : (∑ i ∈ s, ‖R.coeff n c i‖) * M^2 * ‖ξ‖ ≤ ‖R.transverse s n c‖/4) :
    ‖R.transverse s n c‖ * ‖R.S-1‖ / 2 ≤ ‖∑ i ∈ s, terms n c R.T i‖ := by
  have hR : ‖R.S-1‖ ≤ 5/4 * ‖ξ‖ := by
    rw [hS]
    have h : ‖Complex.exp ξ - 1 - ξ‖ ≤ ‖ξ‖^2 :=
      Complex.norm_exp_sub_one_sub_id_le (by linarith)
    linarith only [h,norm_sub_norm_le (Complex.exp ξ - 1) ξ,
      mul_le_mul_of_nonneg_left hξ (norm_nonneg ξ)]
  have h := remainder hc.2.2.1 hS hm hs
  have hn := norm_sub_norm_le (R.transverse s n c * ξ) (-(∑ i ∈ s, terms n c R.T i))
  rw [sub_neg_eq_add,add_comm (R.transverse _ _ _ * ξ),norm_neg,norm_mul] at hn
  linarith only [h,hn,mul_le_mul_of_nonneg_right herr (norm_nonneg ξ),
    mul_le_mul_of_nonneg_left hR (norm_nonneg (R.transverse s n c)),
    mul_nonneg (norm_nonneg (R.transverse s n c)) (norm_nonneg ξ)]

end Schinzel.Arch
