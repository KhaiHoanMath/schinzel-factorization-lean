module

public import Schinzel.EvaluationMinor
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Restriction to the indexed columns of the evaluation matrix

Delete the supplementary rows and then all surviving columns outside
a prescribed set. The final minor retains the original labels of the
columns and has an explicit logarithmic lower bound.
-/

namespace Schinzel
open Matrix

variable {K ι τ σ : Type*} [NormedField K] [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] {d : ℕ}

theorem exists_large_minor_finite (A : Matrix σ σ K) (ha : A.det ≠ 0)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (e : ι ↪ σ) :
    ∃ f : ι ↪ σ, (A.submatrix e f).det ≠ 0 ∧
      Real.log ‖A.det‖ - ((Fintype.card σ - Fintype.card ι : ℕ) : ℝ) *
        Real.log (Fintype.card σ) ≤ Real.log ‖(A.submatrix e f).det‖ := by
  let u := Fintype.equivFin σ
  have hne : (A.submatrix u.symm u.symm).det ≠ 0 := by
    rwa [det_submatrix_equiv_self]
  obtain ⟨f, hf⟩ := exists_large_minor_rows _ hne (fun _ _ => hA _ _) (e.trans u.toEmbedding)
  refine ⟨f.trans u.symm.toEmbedding, ?_⟩
  simpa only [det_submatrix_equiv_self, submatrix_submatrix, Function.Embedding.coe_trans,
    Equiv.coe_toEmbedding, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp] using hf

theorem exists_large_minor_finite_columns (A : Matrix σ σ K) (ha : A.det ≠ 0)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (f : ι ↪ σ) :
    ∃ e : ι ↪ σ, (A.submatrix e f).det ≠ 0 ∧
      Real.log ‖A.det‖ - ((Fintype.card σ - Fintype.card ι : ℕ) : ℝ) *
        Real.log (Fintype.card σ) ≤ Real.log ‖(A.submatrix e f).det‖ := by
  obtain ⟨e, he⟩ := exists_large_minor_finite Aᵀ (by rwa [det_transpose]) (fun i j => hA j i) f
  refine ⟨e, ?_⟩
  rwa [det_transpose, ← transpose_submatrix, det_transpose] at he

omit [DecidableEq ι] in
private theorem retain_indices (f : ι ↪ Fin d) (S : Finset (Fin d)) :
    ∃ (I : Finset (Fin d)) (g : ↥I ↪ ι), I ⊆ S ∧
      Fintype.card ι ≤ I.card + (d - S.card) ∧ ∀ i : ↥I, f (g i) = i := by
  let T := Finset.univ.image f
  let I := T ∩ S
  have hi (i : ↥I) : ∃ j, f j = i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_inter.mp i.property).1
    exact ⟨j, hj⟩
  choose g hg using hi
  have hinj : Function.Injective g := by
    intro i j he
    apply Subtype.ext
    rw [← hg, ← hg, he]
  refine ⟨I, ⟨g, hinj⟩, Finset.inter_subset_right, ?_, hg⟩
  have ht : T.card = Fintype.card ι := by
    simp only [T, Finset.card_image_of_injective _ f.injective, Finset.card_univ]
  have le := (T ∪ S).card_le_univ
  rw [Fintype.card_fin] at le
  have h := Finset.card_union_add_card_inter T S
  change Fintype.card ι ≤ (T ∩ S).card + _
  omega

private theorem two_deletions {k m : ℕ} (hm : m ≤ k) (hk : k ≤ d) (a b c : ℝ)
    (hab : a - ((d - k : ℕ) : ℝ) * Real.log d ≤ b)
    (hbc : b - ((k - m : ℕ) : ℝ) * Real.log k ≤ c) :
    a - ((d - m : ℕ) : ℝ) * Real.log d ≤ c := by
  have hlog : Real.log k ≤ Real.log d := by
    by_cases hz : k = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]
      rcases Nat.eq_zero_or_pos d with hd | hd
      · simp [hd]
      exact Real.log_nonneg (by exact_mod_cast hd)
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (Nat.cast_le.mpr hk)
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (k - m))
  rw [show d - m = (d - k) + (k - m) by omega, Nat.cast_add, add_mul]
  linarith

/-- Remove the supplementary rows and all columns outside S. With one
factor d for each deleted row and column pair, the loss is bounded in
terms of the final size alone. -/
theorem restrict_evaluation_matrix (p : ι → Fin d → K) (r : τ → Fin d → K)
    (e : Fin d ≃ (ι ⊕ τ)) (ha : (Matrix.of fun i => Sum.elim p r (e i)).det ≠ 0)
    (hA : ∀ i j, ‖Sum.elim p r (e i) j‖ ≤ 1) (S : Finset (Fin d)) :
    ∃ (I : Finset (Fin d)) (u : ↥I ↪ ι), I ⊆ S ∧
      Fintype.card ι ≤ I.card + (d - S.card) ∧
      (Matrix.of fun i j : ↥I => p (u i) j).det ≠ 0 ∧
      Real.log ‖(Matrix.of fun i => Sum.elim p r (e i)).det‖ -
          ((d - I.card : ℕ) : ℝ) * Real.log d ≤
        Real.log ‖(Matrix.of fun i j : ↥I => p (u i) j).det‖ := by
  obtain ⟨f, hf, hlog⟩ := delete_supplementary_rows p r e ha hA
  obtain ⟨I, g, hsub, hcard, hg⟩ := retain_indices f S
  have hb (i j : ι) : ‖p i (f j)‖ ≤ 1 := by
    simpa using hA (e.symm (Sum.inl i)) (f j)
  obtain ⟨u, hu, hlog'⟩ := exists_large_minor_finite_columns _ hf hb g
  have he : (Matrix.of fun i j => p i (f j)).submatrix u g =
      Matrix.of fun i j : ↥I => p (u i) j := by
    ext i j
    simp [hg]
  rw [he] at hu hlog'
  rw [Fintype.card_coe] at hlog'
  refine ⟨I, u, hsub, hcard, hu, ?_⟩
  apply two_deletions _ _ _ _ _ hlog hlog'
  · simpa using Fintype.card_le_of_injective _ g.injective
  · simpa using Fintype.card_le_of_injective _ f.injective

end Schinzel
