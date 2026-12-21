module

public import Schinzel.EvaluationPerturbation

@[expose] public section

/-!
# The size and determinant of an approximate minor

For entrywise errors bounded by exp(-τ), the number of deleted rows
times τ is controlled by the original logarithmic deficit plus a
linear term. When τ dominates log d, the gain on removing these rows
absorbs the full cost of the corresponding column expansion.
-/

namespace Schinzel
open Matrix Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem unit_hadamard (M : Matrix ι ι ℂ) (hne : M.det ≠ 0)
    (hb : ∀ i j, ‖M i j‖ ≤ 1) :
    2 * log ‖M.det‖ ≤ (Fintype.card ι : ℝ) * log (Fintype.card ι) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [det_eq_one_of_card_eq_zero h, h]
  simpa using infinite_det_log_bound M zero_lt_one hb h hne

private theorem log_mixed_det (A B : Matrix ι ι ℂ) (hne : A.det ≠ 0)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (hB : ∀ i j, ‖A i j - B i j‖ ≤ exp (-τ)) :
    ∃ (S : Finset ι) (M : Matrix ι ι ℂ), (∀ i j, ‖M i j‖ ≤ 1) ∧
      (∀ i ∉ S, ∀ j, M i j = B i j / 2) ∧ M.det ≠ 0 ∧
      log ‖A.det‖ + (S.card : ℝ) * τ - Fintype.card ι * log 4 ≤ log ‖M.det‖ := by
  obtain ⟨S, M, hb, hr, h⟩ := scaled_mixed_det A B hA (exp_pos _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr hτ)) hB
  have hp := norm_pos_iff.mpr hne
  have hm := right_ne_zero_of_mul (hp.trans_le h).ne'
  refine ⟨S, M, hb, hr, norm_ne_zero_iff.mp hm, ?_⟩
  have hl := log_le_log hp h
  rw [log_mul (by positivity) hm, log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_exp] at hl
  linarith

private theorem release_factor_two (M N : Matrix ι ι ℂ)
    (he : ∀ i j, M i j = N i j / 2) (hm : M.det ≠ 0) :
    N.det ≠ 0 ∧ log ‖M.det‖ ≤ log ‖N.det‖ := by
  have h : N = (2 : ℂ) • M := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, he, mul_div_cancel₀ _ (by norm_num)]
  rw [h, det_smul]
  refine ⟨mul_ne_zero (pow_ne_zero _ (by norm_num)) hm, ?_⟩
  apply log_le_log (norm_pos_iff.mpr hm)
  rw [norm_mul, norm_pow, Complex.norm_two]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))

/-- An arbitrary approximation with exponentially small entrywise
error has a large minor. The set T refers to retained rows, and f
selects the retained columns. -/
theorem approximate_minor_rows (A B : Matrix ι ι ℂ) (hne : A.det ≠ 0)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (hlarge : log (Fintype.card ι) ≤ τ)
    (hB : ∀ i j, ‖A i j - B i j‖ ≤ exp (-τ)) :
    ∃ (T : Finset ι) (f : ↥T ↪ ι),
      (Matrix.of fun i j : ↥T => B i (f j)).det ≠ 0 ∧
      2 * ((Fintype.card ι - T.card : ℕ) : ℝ) * τ ≤
        Fintype.card ι * log (Fintype.card ι) + 2 * Fintype.card ι * log 4 - 2 * log ‖A.det‖ ∧
      log ‖A.det‖ - Fintype.card ι * log 4 ≤
        log ‖(Matrix.of fun i j : ↥T => B i (f j)).det‖ := by
  obtain ⟨S, M, hb, hr, hm, hl⟩ := log_mixed_det A B hne hA hτ hB
  let T := Sᶜ
  let e : ↥T ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨f, hf, hlog⟩ := exists_large_minor_finite M hm hb e
  have hcard : Fintype.card ι - T.card = S.card := by
    rw [show T = Sᶜ from rfl, Finset.card_compl, Nat.sub_sub_self S.card_le_univ]
  rw [Fintype.card_coe, hcard] at hlog
  have he (i j : ↥T) : M.submatrix e f i j =
      (Matrix.of fun i j : ↥T => B i (f j)) i j / 2 :=
    hr i (Finset.mem_compl.mp i.property) _
  obtain ⟨hdet, hc⟩ := release_factor_two _ _ he hf
  refine ⟨T, f, hdet, ?_, ?_⟩
  · rw [hcard]
    linarith [unit_hadamard M hm hb]
  · have hcost := mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg (α := ℝ) S.card)
    linarith

/-- The transposed form keeps the labels of the chosen columns. -/
theorem approximate_minor (A B : Matrix ι ι ℂ) (hne : A.det ≠ 0)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (hlarge : log (Fintype.card ι) ≤ τ)
    (hB : ∀ i j, ‖A i j - B i j‖ ≤ exp (-τ)) :
    ∃ (T : Finset ι) (u : ↥T ↪ ι),
      (Matrix.of fun i j : ↥T => B (u i) j).det ≠ 0 ∧
      2 * ((Fintype.card ι - T.card : ℕ) : ℝ) * τ ≤
        Fintype.card ι * log (Fintype.card ι) + 2 * Fintype.card ι * log 4 - 2 * log ‖A.det‖ ∧
      log ‖A.det‖ - Fintype.card ι * log 4 ≤
        log ‖(Matrix.of fun i j : ↥T => B (u i) j).det‖ := by
  obtain ⟨T, u, h⟩ := approximate_minor_rows Aᵀ Bᵀ (by rwa [det_transpose])
    (fun i j => hA j i) hτ hlarge (fun i j => hB j i)
  refine ⟨T, u, ?_⟩
  have he : (Matrix.of fun i j : ↥T => Bᵀ i (u j)) =
      (Matrix.of fun i j : ↥T => B (u i) j)ᵀ := rfl
  rwa [he, det_transpose, det_transpose] at h

end Schinzel
