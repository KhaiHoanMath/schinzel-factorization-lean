module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The determinant bound at an infinite place

We need Hadamard's estimate for matrices whose entries have a common
upper bound. In this form it follows by comparing the arithmetic and
geometric means of the eigenvalues of the Gram matrix.
-/

namespace Schinzel
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hadamard's estimate with a uniform bound on the entries. -/
theorem infinite_det_bound (M : Matrix ι ι ℂ) {A : ℝ} (hA : 0 < A)
    (hM : ∀ i j, ‖M i j‖ ≤ A) :
    ‖M.det‖ ≤ (Real.sqrt (Fintype.card ι) * A) ^ Fintype.card ι := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [det_isEmpty]
  | inr h =>
    have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    let H := isHermitian_conjTranspose_mul_self M
    have he (i : ι) : 0 ≤ H.eigenvalues i := eigenvalues_conjTranspose_mul_self_nonneg M i
    have hprod : 0 ≤ ∏ i, H.eigenvalues i := Finset.prod_nonneg fun i _ => he i
    have hd : ‖M.det‖ ^ 2 = ∏ i, H.eigenvalues i := by
      calc
        _ = ‖(Mᴴ * M).det‖ := by rw [det_mul, det_conjTranspose, norm_mul, norm_star, sq]
        _ = _ := by rw [H.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod,
          RCLike.norm_ofReal, abs_of_nonneg hprod]
    have hdiag (i : ι) : ‖(Mᴴ * M) i i‖ ≤ Fintype.card ι * A ^ 2 := by
      rw [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : ι, A ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [conjTranspose_apply, norm_mul, norm_star, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (hM j i) _
        _ = _ := by simp
    have hs : (∑ i, H.eigenvalues i) ≤ (Fintype.card ι * A ^ 2) * Fintype.card ι := by
      calc
        _ = ‖(Mᴴ * M).trace‖ := by
          rw [H.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, RCLike.norm_ofReal,
            abs_of_nonneg (Finset.sum_nonneg fun i _ => he i)]
        _ ≤ ∑ _ : ι, Fintype.card ι * A ^ 2 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hdiag i)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have ham := Real.geom_mean_le_arith_mean Finset.univ (fun _ : ι => (1 : ℝ))
      H.eigenvalues (by simp) (by simpa using hn) (fun i _ => he i)
    simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at ham
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hprod _)
      (ham.trans ((div_le_iff₀ hn).mpr hs)) (Fintype.card ι)
    rw [Real.rpow_inv_natCast_pow hprod Fintype.card_pos.ne'] at hp
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hd, ← pow_mul, mul_comm (Fintype.card ι) 2, pow_mul, mul_pow, Real.sq_sqrt hn.le]
    exact hp

/-- Logarithmic form after extracting the common bound from every row. -/
theorem infinite_det_log_bound (M : Matrix ι ι ℂ) {A : ℝ} (hA : 0 < A)
    (hM : ∀ i j, ‖M i j‖ ≤ A) (hn : 0 < Fintype.card ι) (hd : M.det ≠ 0) :
    2 * Real.log (‖M.det‖ / A ^ Fintype.card ι) ≤
      (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) := by
  have hb := infinite_det_bound M hA hM
  rw [mul_pow] at hb
  have hu := (div_le_iff₀ (pow_pos hA _)).mpr hb
  have hl := Real.log_le_log (div_pos (norm_pos_iff.mpr hd) (pow_pos hA _)) hu
  refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  rw [Real.log_pow, Real.log_sqrt (Nat.cast_pos.mpr hn).le]
  ring

end Schinzel
