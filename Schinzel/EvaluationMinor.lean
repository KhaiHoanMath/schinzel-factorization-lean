module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Large minors with prescribed rows or columns

Expand along one discarded row at a time. Keeping the largest complementary
minor at each step loses at most a factor d for each discarded row. This
gives the logarithmic estimate of §4.3 without an expansion over subsets.
-/

namespace Schinzel
open Matrix

variable {K : Type*} [NormedField K] {d k : ℕ}

private theorem delete_row (A : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (i : Fin (d + 1)) :
    ∃ j : Fin (d + 1), ‖A.det‖ ≤ ((d + 1 : ℕ) : ℝ) *
      ‖(A.submatrix i.succAbove j.succAbove).det‖ := by
  let M (j : Fin (d + 1)) := (A.submatrix i.succAbove j.succAbove).det
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖M j‖)
    Finset.univ_nonempty
  refine ⟨j, ?_⟩
  rw [det_succ_row A i]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (d + 1), ‖M j‖ := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hA i l)).trans (hj l hl)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Prescribe the rows that are to remain. Neither the order on the rows
nor the order on the chosen columns matters. -/
theorem exists_large_minor (A : Matrix (Fin d) (Fin d) K)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (e : Fin k ↪ Fin d) :
    ∃ f : Fin k ↪ Fin d, ‖A.det‖ ≤ (d : ℝ) ^ (d - k) * ‖(A.submatrix e f).det‖ := by
  induction d with
  | zero =>
    have hk : k ≤ 0 := by simpa using Fintype.card_le_of_injective _ e.injective
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact ⟨e, by simp⟩
  | succ d ih =>
    by_cases h : Function.Surjective e
    · have hd : d + 1 ≤ k := by simpa using Fintype.card_le_of_surjective _ h
      let u : Fin k ≃ Fin (d + 1) := Equiv.ofBijective e ⟨e.injective, h⟩
      refine ⟨e, ?_⟩
      change ‖A.det‖ ≤ _ * ‖(A.submatrix u u).det‖
      rw [Nat.sub_eq_zero_of_le hd, pow_zero, one_mul, det_submatrix_equiv_self]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      have hx (t : Fin k) : e t ≠ i := fun ht => hi ⟨t, ht⟩
      choose g hg using fun t => Fin.exists_succAbove_eq (hx t)
      have hinj : Function.Injective g := by
        intro t t' he
        apply e.injective
        rw [← hg, ← hg, he]
      have hk : k ≤ d := by simpa using Fintype.card_le_of_injective _ hinj
      obtain ⟨j, hj⟩ := delete_row A hA i
      obtain ⟨f, hf⟩ := ih (A.submatrix i.succAbove j.succAbove)
        (fun _ _ => hA _ _) ⟨g, hinj⟩
      let F : Fin k ↪ Fin (d + 1) :=
        ⟨j.succAbove ∘ f, Fin.succAbove_right_injective.comp f.injective⟩
      refine ⟨F, hj.trans ?_⟩
      have hmat : (A.submatrix i.succAbove j.succAbove).submatrix
          (⟨g, hinj⟩ : Fin k ↪ Fin d) f = A.submatrix e F := by
        ext t t'
        change A (i.succAbove (g t)) _ = _
        rw [hg]
        rfl
      rw [hmat] at hf
      rw [Nat.succ_sub hk, pow_succ', mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact hf.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (Nat.le_succ _)) _) (norm_nonneg _))

/-- Prescribe the columns that are to remain. -/
theorem exists_large_minor_columns (A : Matrix (Fin d) (Fin d) K)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (f : Fin k ↪ Fin d) :
    ∃ e : Fin k ↪ Fin d, ‖A.det‖ ≤ (d : ℝ) ^ (d - k) * ‖(A.submatrix e f).det‖ := by
  obtain ⟨e, he⟩ := exists_large_minor Aᵀ (fun i j => hA j i) f
  refine ⟨e, ?_⟩
  rwa [det_transpose, ← transpose_submatrix, det_transpose] at he

/-- Take logarithms of the determinant comparison, keeping the
nonvanishing of the selected minor. The case of dimension zero is
included with the convention `Real.log 0 = 0`. -/
theorem minor_log_bound {a b : K} (ha : a ≠ 0)
    (h : ‖a‖ ≤ (d : ℝ) ^ (d - k) * ‖b‖) :
    b ≠ 0 ∧ Real.log ‖a‖ - ((d - k : ℕ) : ℝ) * Real.log d ≤ Real.log ‖b‖ := by
  have hpos := norm_pos_iff.mpr ha
  have hmul := hpos.trans_le h
  have hp := left_ne_zero_of_mul hmul.ne'
  have hb := right_ne_zero_of_mul hmul.ne'
  have hl := Real.log_le_log hpos h
  rw [Real.log_mul hp hb, Real.log_pow] at hl
  exact ⟨norm_ne_zero_iff.mp hb, sub_le_iff_le_add'.mpr hl⟩

theorem exists_large_minor_log (A : Matrix (Fin d) (Fin d) K) (ha : A.det ≠ 0)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (e : Fin k ↪ Fin d) :
    ∃ f : Fin k ↪ Fin d, (A.submatrix e f).det ≠ 0 ∧
      Real.log ‖A.det‖ - ((d - k : ℕ) : ℝ) * Real.log d ≤ Real.log ‖(A.submatrix e f).det‖ := by
  obtain ⟨f, hf⟩ := exists_large_minor A hA e
  exact ⟨f, minor_log_bound ha hf⟩

theorem exists_large_minor_columns_log (A : Matrix (Fin d) (Fin d) K) (ha : A.det ≠ 0)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (f : Fin k ↪ Fin d) :
    ∃ e : Fin k ↪ Fin d, (A.submatrix e f).det ≠ 0 ∧
      Real.log ‖A.det‖ - ((d - k : ℕ) : ℝ) * Real.log d ≤ Real.log ‖(A.submatrix e f).det‖ := by
  obtain ⟨e, he⟩ := exists_large_minor_columns A hA f
  exact ⟨e, minor_log_bound ha he⟩

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]

/-- The retained rows may carry arbitrary labels, for example triples
of indices on a cyclic cover. -/
theorem exists_large_minor_rows (A : Matrix (Fin d) (Fin d) K) (ha : A.det ≠ 0)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (e : ι ↪ Fin d) :
    ∃ f : ι ↪ Fin d, (A.submatrix e f).det ≠ 0 ∧
      Real.log ‖A.det‖ - ((d - Fintype.card ι : ℕ) : ℝ) * Real.log d ≤
        Real.log ‖(A.submatrix e f).det‖ := by
  let u := Fintype.equivFin ι
  obtain ⟨f, hf⟩ := exists_large_minor_log A ha hA (u.symm.toEmbedding.trans e)
  refine ⟨u.toEmbedding.trans f, ?_⟩
  rw [← det_submatrix_equiv_self u.symm (A.submatrix e (u.toEmbedding.trans f))]
  simpa only [submatrix_submatrix, Function.Embedding.coe_trans, Equiv.coe_toEmbedding,
    Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using hf

/-- Delete the supplementary rows, with their logarithmic cost.
The conclusion only involves the original rows on the selected roots. -/
theorem delete_supplementary_rows (p : ι → Fin d → K) (r : τ → Fin d → K)
    (e : Fin d ≃ (ι ⊕ τ)) (ha : (Matrix.of fun i => Sum.elim p r (e i)).det ≠ 0)
    (hA : ∀ i j, ‖Sum.elim p r (e i) j‖ ≤ 1) :
    ∃ f : ι ↪ Fin d, (Matrix.of fun i j => p i (f j)).det ≠ 0 ∧
      Real.log ‖(Matrix.of fun i => Sum.elim p r (e i)).det‖ -
          ((d - Fintype.card ι : ℕ) : ℝ) * Real.log d ≤
        Real.log ‖(Matrix.of fun i j => p i (f j)).det‖ := by
  let g : ι ↪ Fin d := ⟨e.symm ∘ Sum.inl, e.symm.injective.comp Sum.inl_injective⟩
  obtain ⟨f, hf⟩ := exists_large_minor_rows _ ha hA g
  refine ⟨f, ?_⟩
  have he : (Matrix.of fun i => Sum.elim p r (e i)).submatrix g f =
      Matrix.of fun i j => p i (f j) := by
    ext i j
    simp [g]
  rwa [he] at hf

end Schinzel
