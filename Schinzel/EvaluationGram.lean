module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

/-!
# The Gram determinant of a rectangular factor

In the factorization A = UW, project the rows of U onto the column
space of W. The Schur complement expresses the resulting contraction
of the squared row norms. The arithmetic-geometric mean inequality
applied to the projected Gram matrix gives the determinant estimate.
-/

namespace Schinzel
open Matrix Real
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private theorem gram_det_bound (M : Matrix ι ι ℂ) (hm : M.PosSemidef)
    {R : ℝ} (hb : ∀ i, (M i i).re ≤ R) : ‖M.det‖ ≤ R ^ Fintype.card ι := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [det_isEmpty]
  | inr h =>
    have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    let H := hm.isHermitian
    have he (i : ι) : 0 ≤ H.eigenvalues i := hm.eigenvalues_nonneg i
    have hprod : 0 ≤ ∏ i, H.eigenvalues i := Finset.prod_nonneg fun i _ => he i
    have hdet : ‖M.det‖ = ∏ i, H.eigenvalues i := by
      rw [H.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.norm_ofReal,
        abs_of_nonneg hprod]
    have htrace : (∑ i, H.eigenvalues i) ≤ R * Fintype.card ι := by
      calc
        _ = M.trace.re := by
          rw [H.trace_eq_sum_eigenvalues]
          simp [Complex.re_sum]
        _ = ∑ i, (M i i).re := by simp [Matrix.trace, Complex.re_sum]
        _ ≤ ∑ _ : ι, R := Finset.sum_le_sum fun i _ => hb i
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have ham := Real.geom_mean_le_arith_mean Finset.univ (fun _ : ι => (1 : ℝ))
      H.eigenvalues (by simp) (by simpa using hn) (fun i _ => he i)
    simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at ham
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hprod _)
      (ham.trans ((div_le_iff₀ hn).mpr htrace)) (Fintype.card ι)
    rw [Real.rpow_inv_natCast_pow hprod Fintype.card_pos.ne'] at hp
    exact hdet.trans_le hp

private theorem gram_projection (U : Matrix ι κ ℂ) (W : Matrix κ ι ℂ)
    (h : (Wᴴ * W).PosDef) :
    (U * Uᴴ - (U * W) * (Wᴴ * W)⁻¹ * (U * W)ᴴ).PosSemidef := by
  let _ := h.isUnit.invertible
  apply (Matrix.PosDef.fromBlocks₂₂ _ _ h).mp
  have hp := posSemidef_self_mul_conjTranspose (Matrix.fromRows U Wᴴ)
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_conjTranspose,
    fromRows_mul_fromCols] at hp
  rw [conjTranspose_mul]
  exact hp

/-- The bound in §4.5, with R an upper bound on the squared norm of
each row of U. In the application R = 9nq. -/
theorem gram_factor_bound (U : Matrix ι κ ℂ) (W : Matrix κ ι ℂ)
    (hne : (U * W).det ≠ 0) {R : ℝ} (hb : ∀ i, ∑ j, ‖U i j‖ ^ 2 ≤ R) :
    (Wᴴ * W).det ≠ 0 ∧ ‖(U * W).det‖ ^ 2 ≤ R ^ Fintype.card ι * ‖(Wᴴ * W).det‖ := by
  have hunit : IsUnit (U * W) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
  have hinj : Function.Injective W.mulVec := by
    intro x y hxy
    apply mulVec_injective_of_isUnit hunit
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  have hd := PosDef.conjTranspose_mul_self W hinj
  have hdet := (isUnit_iff_isUnit_det _).mp hd.isUnit
  let M := U * W * (Wᴴ * W)⁻¹ * (U * W)ᴴ
  have hm : M.PosSemidef := hd.posSemidef.inv.mul_mul_conjTranspose_same _
  have hp := gram_projection U W hd
  have hdg (i : ι) : (M i i).re ≤ R := by
    have hi : 0 ≤ (U * Uᴴ - M) i i := hp.diag_nonneg
    rw [Matrix.sub_apply, sub_nonneg] at hi
    refine (Complex.le_def.mp hi).1.trans ((Complex.re_le_norm _).trans ?_)
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (hb i))
    intro j _
    rw [conjTranspose_apply, norm_mul, norm_star, sq]
  have ha : ‖M.det‖ * ‖(Wᴴ * W).det‖ = ‖(U * W).det‖ ^ 2 := by
    have hi := (Wᴴ * W).det_nonsing_inv_mul_det hdet
    have hnorm := congrArg (fun x : ℂ => ‖x‖) hi
    rw [norm_mul, norm_one] at hnorm
    unfold M
    rw [det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
    generalize ‖(U * W).det‖ = x
    rw [mul_right_comm _ x, mul_assoc x, hnorm, mul_one, sq]
  exact ⟨hdet.ne_zero, ha.symm.trans_le
    (mul_le_mul_of_nonneg_right (gram_det_bound M hm hdg) (norm_nonneg _))⟩

end Schinzel
