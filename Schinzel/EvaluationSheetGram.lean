module

public import Schinzel.EvaluationSheets
public import Schinzel.EvaluationCyclicGram

@[expose] public section

/-!
# From the indexed determinant to the Gram determinant of the sheets

On each sheet take Laurent polynomials with coefficients of squared
norm at most nine. Phases depending on the residue label can be absorbed
into these coefficients. Given the indicated error bound, the retained
columns and their Gram determinant satisfy both estimates below.
-/

namespace Schinzel.CyclicData
open Matrix Polynomial NumberField Real

variable {K : Type*} [Field K]
  {F G : Polynomial (K[X])} {H : K[X]} {B L n d q P : ℕ}
  (D : CyclicData F G H B L n d q)
include D

theorem sheet_gram (hq : 0 < q) (w : InfinitePlace K) (z : Fin d → ℂ)
    (hnz : ∀ j, z j ≠ 0) (hr : ∀ j, H.eval₂ w.embedding (z j) = 0)
    (I : Finset (Fin d)) (u : ↥I ↪ CoverIndices d n L q)
    (hne : (indexedCoverMatrix B n L q G w w.embedding z I u).det ≠ 0)
    {L₀ τ : ℝ} (hl : L₀ ≤ 2 * log ‖(indexedCoverMatrix B n L q G w w.embedding z I u).det‖)
    (s : ↥I → Fin n × Fin q) (p : ↥I → Fin n × Fin q → Fin (2*P+1) → ℂ)
    (hτ : 0 ≤ τ) (hlarge : log I.card ≤ τ)
    (hp : ∀ i t, ∑ k, ‖p i t k‖ ^ 2 ≤ 9)
    (hB : ∀ i j, ‖indexedCoverMatrix B n L q G w w.embedding z I u i j -
      ∑ k : Fin (2*P+1), p i (s j) k *
        z j ^ (((u i).2.2.val : ℤ) + k.val - P)‖ ≤ exp (-τ)) :
    ∃ T : Finset ↥I,
      (selectedGram (sheetPowers (coverShifts d n L q) P s (fun j => z j)) T).det ≠ 0 ∧
      2 * ((I.card - T.card : ℕ) : ℝ) * τ ≤
        I.card * log I.card + 2 * I.card * log 4 - L₀ ∧
      L₀ - 2 * I.card * log 4 - T.card * log (9 * (n : ℝ) * q) ≤
        log ‖(selectedGram (sheetPowers (coverShifts d n L q) P s (fun j => z j)) T).det‖ := by
  let l (i : ↥I) := (u i).2.2
  refine D.indexed_gram hq w z hnz hr I u hne hl (sheetCoefficients l p)
    (sheetPowers (coverShifts d n L q) P s (fun j => z j)) hτ hlarge ?_ ?_
  · intro i
    simpa [mul_assoc] using sheet_row_bound l p hp i
  · intro i j
    rw [sheet_product]
    exact hB i j

end Schinzel.CyclicData
