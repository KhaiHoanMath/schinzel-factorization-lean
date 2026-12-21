module

public import Schinzel.EvaluationSheets
public import Schinzel.EvaluationApproximation
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removal of the Laurent shift

Multiplying column j by zⱼ^P replaces the powers -P,...,h+P-1 by
0,...,h+2P-1. Record the exact change in the Gram determinant before
the additional grid points are chosen.
-/

noncomputable section
namespace Schinzel
open Matrix Real

variable {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]

def ordinaryPowers (m : ℕ) (s : ι → σ) (z : ι → ℂ) : Matrix (σ × Fin m) ι ℂ :=
  Matrix.of fun r j => if r.1 = s j then z j ^ r.2.val else 0

omit [Fintype σ] in
theorem shift_sheet_columns (h P : ℕ) (s : ι → σ) (z : ι → ℂ)
    (hz : ∀ j, z j ≠ 0) (T : Finset ι) :
    (ordinaryPowers (h+2*P) s z).submatrix id ((↑) : ↥T → ι) =
      (sheetPowers h P s z).submatrix id ((↑) : ↥T → ι) *
        Matrix.diagonal (fun j : ↥T => z j ^ P) := by
  ext i j
  rw [mul_diagonal]
  by_cases he : i.1 = s j
  · simp only [submatrix_apply, id_eq, ordinaryPowers, sheetPowers, Matrix.of_apply, he,
      ↓reduceIte]
    rw [← zpow_natCast (z j) P, ← zpow_add₀ (hz j), sub_add_cancel, zpow_natCast]
  · simp [ordinaryPowers, sheetPowers, he]

theorem shift_sheet_log (h P : ℕ) (s : ι → σ) (z : ι → ℂ)
    (hz : ∀ j, z j ≠ 0) (T : Finset ι) (hg : (selectedGram (sheetPowers h P s z) T).det ≠ 0) :
    (selectedGram (ordinaryPowers (h+2*P) s z) T).det ≠ 0 ∧
    log ‖(selectedGram (ordinaryPowers (h+2*P) s z) T).det‖ =
      log ‖(selectedGram (sheetPowers h P s z) T).det‖ +
        2 * P * ∑ j : ↥T, log ‖z j‖ := by
  let D := Matrix.diagonal (fun j : ↥T => z j ^ P)
  let G := selectedGram (sheetPowers h P s z) T
  have hd : D.det ≠ 0 := by
    dsimp only [D]
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (hz _)
  have hl : log ‖D.det‖ = (P : ℝ) * ∑ j : ↥T, log ‖z j‖ := by
    dsimp only [D]
    rw [det_diagonal, norm_prod, log_prod (f := fun j : ↥T => ‖z j ^ P‖) (fun j _ =>
      norm_ne_zero_iff.mpr (pow_ne_zero _ (hz j))), Finset.mul_sum]
    simp_rw [norm_pow, log_pow]
  have he : (selectedGram (ordinaryPowers (h+2*P) s z) T).det =
      star D.det * G.det * D.det := by
    unfold selectedGram
    rw [shift_sheet_columns h P s z hz T, conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ ((sheetPowers h P s z).submatrix id ((↑) : ↥T → ι)),
      det_mul, det_mul, det_conjTranspose]
    rfl
  rw [he]
  refine ⟨mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hd) hg) hd, ?_⟩
  have hd' := norm_ne_zero_iff.mpr hd
  have hg' : ‖G.det‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [norm_mul, norm_mul, norm_star, log_mul (mul_ne_zero hd' hg') hd', log_mul hd' hg', hl]
  unfold G
  ring

end Schinzel
end
