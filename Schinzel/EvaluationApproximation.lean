module

public import Schinzel.EvaluationPerturbationLog
public import Schinzel.EvaluationGram

@[expose] public section

/-!
# Gram lower bound after approximation

Combine the determinant estimate for an exact matrix with an entrywise
approximation by a rectangular product UW. The loss is controlled by
the row norms of U, and the conclusion involves only a set of columns
of W with an explicit bound on how many columns were discarded.
-/

namespace Schinzel
open Matrix Real

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Gram matrix for a selected set of columns of W. -/
noncomputable def selectedGram (W : Matrix κ ι ℂ) (T : Finset ι) : Matrix ↥T ↥T ℂ :=
  (W.submatrix id ((↑) : ↥T → ι))ᴴ * W.submatrix id ((↑) : ↥T → ι)

theorem approximate_gram (A : Matrix ι ι ℂ) (U : Matrix ι κ ℂ) (W : Matrix κ ι ℂ)
    (hne : A.det ≠ 0) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    {τ R : ℝ} (hτ : 0 ≤ τ) (hlarge : log (Fintype.card ι) ≤ τ)
    (hR : 0 < R) (hU : ∀ i, ∑ j, ‖U i j‖ ^ 2 ≤ R)
    (hB : ∀ i j, ‖A i j - (U * W) i j‖ ≤ exp (-τ)) :
    ∃ T : Finset ι, (selectedGram W T).det ≠ 0 ∧
      2 * ((Fintype.card ι - T.card : ℕ) : ℝ) * τ ≤
        Fintype.card ι * log (Fintype.card ι) + 2 * Fintype.card ι * log 4 - 2 * log ‖A.det‖ ∧
      2 * log ‖A.det‖ - 2 * Fintype.card ι * log 4 - T.card * log R ≤
        log ‖(selectedGram W T).det‖ := by
  obtain ⟨T, u, hdet, hcard, hl⟩ := approximate_minor A (U * W) hne hA hτ hlarge hB
  let U' := U.submatrix u id
  let W' := W.submatrix id ((↑) : ↥T → ι)
  have he : (Matrix.of fun i j : ↥T => (U * W) (u i) j) = U' * W' := by
    ext i j
    rfl
  rw [he] at hdet hl
  obtain ⟨hg, hb⟩ := gram_factor_bound U' W' hdet (R := R) (fun i => hU (u i))
  refine ⟨T, hg, hcard, ?_⟩
  have hlog := log_le_log (pow_pos (norm_pos_iff.mpr hdet) 2) hb
  rw [log_pow, log_mul (pow_pos hR _).ne' (norm_ne_zero_iff.mpr hg), log_pow,
    Fintype.card_coe] at hlog
  change _ ≤ log ‖(W'ᴴ * W').det‖
  norm_num at hlog
  linarith

end Schinzel
