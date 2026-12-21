module

public import Schinzel.EvaluationGramAdd
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Completing a rectangular matrix by Fourier columns

Iterate the one-column trace identity. At each step the gain from
the new column is at least the reciprocal of the ambient dimension.
The entire loss is therefore logarithmic in that dimension per added
column. All the new columns come from the same finite family.
-/

noncomputable section
namespace Schinzel
open Matrix

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ]

omit [DecidableEq κ] in
private theorem gram_reorder (A : Matrix κ ι ℂ) (B : Matrix κ σ ℂ)
    (e : ι ≃ σ) (h : ∀ i j, A i j = B i (e j)) :
    (Aᴴ * A).det = (Bᴴ * B).det := by
  have he : Aᴴ * A = (Bᴴ * B).submatrix e e := by
    ext i j
    simp only [Matrix.mul_apply, submatrix_apply, conjTranspose_apply, h]
  rw [he, det_submatrix_equiv_self]

omit [DecidableEq κ] in
private theorem gram_cons (W : Matrix κ ι ℂ) (V : Matrix κ κ ℂ)
    {r : ℕ} (j : κ) (g : Fin r → κ) :
    ∃ f : Fin (r+1) → κ,
      let A := fromCols (adjoinColumn W V j) (V.submatrix id g)
      let B := fromCols W (V.submatrix id f)
      (Aᴴ * A).det = (Bᴴ * B).det := by
  let e : Unit ⊕ Fin r ≃ Fin (r+1) := Fintype.equivOfCardEq (by simp [Nat.add_comm])
  let f := Sum.elim (fun _ : Unit => j) g ∘ e.symm
  let u := (Equiv.sumAssoc ι Unit (Fin r)).trans (Equiv.sumCongr (Equiv.refl ι) e)
  refine ⟨f, gram_reorder _ _ u ?_⟩
  intro i k
  rcases k with (k | k) | k <;> simp [f, u, adjoinColumn]

/-- A rectangular matrix W is completed by selecting r columns of V.
When V is a block Fourier matrix, the selected points lie on a
regular grid. -/
theorem gram_completion (V : Matrix κ κ ℂ) (m : ℂ)
    (hv : V * Vᴴ = m • (1 : Matrix κ κ ℂ)) (hm : 1 ≤ ‖m‖) (r : ℕ)
    (W : Matrix κ ι ℂ) (hg : (Wᴴ * W).det ≠ 0)
    (hsize : Fintype.card ι + r = Fintype.card κ) :
    ∃ f : Fin r → κ,
      let B := fromCols W (V.submatrix id f)
      (Bᴴ * B).det ≠ 0 ∧
        ‖(Wᴴ * W).det‖ ≤ (Fintype.card κ : ℝ) ^ r * ‖(Bᴴ * B).det‖ := by
  induction r generalizing ι with
  | zero =>
    let e : ι ⊕ Fin 0 ≃ ι := Equiv.sumEmpty ι (Fin 0)
    let f : Fin 0 → κ := Fin.elim0
    let B := fromCols W (V.submatrix id f)
    have he : (Bᴴ * B).det = (Wᴴ * W).det := by
      apply gram_reorder B W e
      rintro i (j | j)
      · rfl
      · exact Fin.elim0 j
    refine ⟨f, ?_⟩
    change (Bᴴ * B).det ≠ 0 ∧ _
    rw [he, pow_zero, one_mul]
    exact ⟨hg, le_rfl⟩
  | succ r ih =>
    have hd : Fintype.card ι < Fintype.card κ := by omega
    obtain ⟨j, hj, hb⟩ := adjoinColumn_large W V hg m hv (zero_lt_one.trans_le hm) hd
    have hd' : Fintype.card (ι ⊕ Unit) + r = Fintype.card κ := by
      rw [Fintype.card_sum, Fintype.card_unit]
      omega
    obtain ⟨g, hne, hle⟩ := ih (adjoinColumn W V j) hj hd'
    obtain ⟨f, he⟩ := gram_cons W V j g
    dsimp only at he
    rw [he] at hne hle
    refine ⟨f, hne, ?_⟩
    have hgap : 1 ≤ (Fintype.card κ : ℝ) - Fintype.card ι := by
      rw [le_sub_iff_add_le']
      exact_mod_cast hd
    have hc := le_mul_of_one_le_right (norm_nonneg (Wᴴ * W).det) (one_le_mul_of_one_le_of_one_le hm hgap)
    rw [pow_succ', mul_assoc]
    exact (hc.trans hb).trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

end Schinzel
end
