module

public import Schinzel.EvaluationCyclic
public import Schinzel.EvaluationApproximation

@[expose] public section

/-!
# Application to a cyclic minor

The lower bound at the chosen place applies to every approximation
by a rectangular product, for any fixed set of indexed roots. We
first verify the normalization of the exact entries.
-/

namespace Schinzel.CyclicData
open Matrix Polynomial NumberField Real

variable {K : Type*} [Field K]
  {F G : Polynomial (K[X])} {H : K[X]} {B L n d q : ℕ}
  (D : CyclicData F G H B L n d q)
include D

theorem indexed_entry_bound (hq : 0 < q) (w : InfinitePlace K) (z : Fin d → ℂ)
    (hnz : ∀ j, z j ≠ 0) (hr : ∀ j, H.eval₂ w.embedding (z j) = 0)
    (I : Finset (Fin d)) (u : ↥I ↪ CoverIndices d n L q) (i j : ↥I) :
    ‖indexedCoverMatrix B n L q G w w.embedding z I u i j‖ ≤ 1 := by
  let P := planeSpecialize B G
  have hp : (P.map w.embedding).eval (z j) = 0 := by
    rw [eval_map]
    exact eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ D.ambient_dvd (hr j)
  have ha := archSum_pos D.specialized w
  rw [indexedCoverMatrix, Matrix.of_apply, norm_div, Complex.norm_real,
    Real.norm_of_nonneg ha.le, div_le_one ha, D.row_cut hq]
  exact upperCut_place_bound _ (hnz j) hp _ w (RingHom.id ℂ)
    (fun x => InfinitePlace.norm_embedding_eq w x)

/-- The conclusion of the Gram comparison once the sheet
approximation and the squared row norm bound have been supplied.
Here L₀ is any lower bound for twice the logarithm of the exact
determinant, in particular the bound from the discriminant. -/
theorem indexed_gram {κ : Type*} [Fintype κ]
    (hq : 0 < q) (w : InfinitePlace K) (z : Fin d → ℂ)
    (hnz : ∀ j, z j ≠ 0) (hr : ∀ j, H.eval₂ w.embedding (z j) = 0)
    (I : Finset (Fin d)) (u : ↥I ↪ CoverIndices d n L q)
    (hne : (indexedCoverMatrix B n L q G w w.embedding z I u).det ≠ 0)
    {L₀ τ : ℝ} (hl : L₀ ≤ 2 * log ‖(indexedCoverMatrix B n L q G w w.embedding z I u).det‖)
    (U : Matrix ↥I κ ℂ) (W : Matrix κ ↥I ℂ) (hτ : 0 ≤ τ) (hlarge : log I.card ≤ τ)
    (hU : ∀ i, ∑ j, ‖U i j‖ ^ 2 ≤ 9 * (n : ℝ) * q)
    (hB : ∀ i j, ‖indexedCoverMatrix B n L q G w w.embedding z I u i j -
      (U * W) i j‖ ≤ exp (-τ)) :
    ∃ T : Finset ↥I, (selectedGram W T).det ≠ 0 ∧
      2 * ((I.card - T.card : ℕ) : ℝ) * τ ≤
        I.card * log I.card + 2 * I.card * log 4 - L₀ ∧
      L₀ - 2 * I.card * log 4 - T.card * log (9 * (n : ℝ) * q) ≤
        log ‖(selectedGram W T).det‖ := by
  have hR : 0 < 9 * (n : ℝ) * q :=
    mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr D.pos)) (Nat.cast_pos.mpr hq)
  obtain ⟨T, hg, hc, hm⟩ := approximate_gram _ U W hne
    (D.indexed_entry_bound hq w z hnz hr I u) hτ (by simpa using hlarge) hR hU hB
  rw [Fintype.card_coe] at hc hm
  exact ⟨T, hg, hc.trans (sub_le_sub le_rfl hl), (sub_le_sub (sub_le_sub hl le_rfl) le_rfl).trans hm⟩

end Schinzel.CyclicData
