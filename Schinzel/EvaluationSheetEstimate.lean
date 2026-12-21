module

public import Schinzel.EvaluationCompleted
public import Schinzel.EvaluationSheetGram
public import Schinzel.EvaluationParseval

@[expose] public section

/-!
# The completed determinant estimate on a cyclic cover

This gives the estimate for the completed Vandermonde determinants
from a circle bound and an error bound for the Laurent approximants.
Both the number of deleted columns and the number of new grid points
can be read off from the conclusion.
-/

namespace Schinzel
open Matrix Real Polynomial NumberField

variable {ι σ : Type*} [Fintype ι] [Fintype σ] {m : ℕ} [NeZero m]

theorem SheetCompletion.energy {s : ι → σ} {z : ι → ℂ} (C : SheetCompletion m s z)
    {J : ℕ} {M L : ℝ} (hM : 1 ≤ M) (hJ : (J : ℝ) ≤ 3 * M)
    (hdet : L ≤ ∑ t, 2 * log ‖(vandermonde (C.points t)).det‖) :
    exp (-6) * (∑ t, ∑ j ∈ Finset.Icc 1 J, ‖∑ i, Grid.fold (C.points t i) ^ j‖^2 / j) ≤
      (Fintype.card σ : ℝ) * m * log M - L +
      Fintype.card σ * (m * log 2 + (m : ℝ)^2 / M) +
      2 * m * (∑ i, log (Grid.scale (z i))) := by
  refine Grid.completed_energy (z := C.points) C.injective hM hJ C.radius.le ?_
  rwa [sub_sub_cancel]

namespace CyclicData

variable {K : Type*} [Field K] {F G : Polynomial (K[X])} {H : K[X]} {B L n d q P : ℕ}
  (D : CyclicData F G H B L n d q)
include D

/-- A finite version of both determinant estimates in §4.5. The
Laurent coefficients may depend on both the row and the sheet. -/
theorem completed_determinant [NeZero (coverShifts d n L q + 2*P)]
    (hq : 0 < q) (w : InfinitePlace K) (z : Fin d → ℂ)
    (hnz : ∀ j, z j ≠ 0) (hr : ∀ j, H.eval₂ w.embedding (z j) = 0)
    (I : Finset (Fin d)) (u : ↥I ↪ CoverIndices d n L q)
    (hne : (indexedCoverMatrix B n L q G w w.embedding z I u).det ≠ 0)
    {L₀ τ : ℝ} (hl : L₀ ≤ 2 * log ‖(indexedCoverMatrix B n L q G w w.embedding z I u).det‖)
    (s : ↥I → Fin n × Fin q) (p : ↥I → Fin n × Fin q → Fin (2*P+1) → ℂ)
    (hτ : 0 ≤ τ) (hlarge : log I.card ≤ τ)
    (hp : ∀ i t (x : ℂ), ‖x‖ = 1 →
      ‖∑ k, p i t k * x ^ ((k.val : ℤ) - P)‖ ≤ 3)
    (hB : ∀ i j, ‖indexedCoverMatrix B n L q G w w.embedding z I u i j -
      ∑ k : Fin (2*P+1), p i (s j) k *
        z j ^ (((u i).2.2.val : ℤ) + k.val - P)‖ ≤ exp (-τ)) :
    ∃ (T : Finset ↥I) (C : SheetCompletion (coverShifts d n L q + 2*P)
        (fun j : ↥T => s j) (fun j : ↥T => z j.val)),
      2 * ((I.card - T.card : ℕ) : ℝ) * τ ≤
        I.card * log I.card + 2 * I.card * log 4 - L₀ ∧
      L₀ - 2 * I.card * log 4 - T.card * log (9 * (n : ℝ) * q) +
        2 * P * (∑ j : ↥T, log ‖z j.val‖) -
        C.gaps * log ((n : ℝ) * q * ↑(coverShifts d n L q + 2*P)) ≤
        ∑ t, 2 * log ‖(vandermonde (C.points t)).det‖ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, D.pos⟩⟩
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨T, hg, hc, hm⟩ := D.sheet_gram hq w z hnz hr I u hne hl s p hτ hlarge
    (fun i t => laurent_coeff_bound _ (hp i t)) hB
  obtain ⟨hne', hs⟩ := shift_sheet_log (coverShifts d n L q) P s (fun j => z j)
    (fun j => hnz j) T hg
  obtain ⟨C, hvol⟩ := complete_sheets (m := coverShifts d n L q + 2*P)
    (fun j : ↥T => s j) (fun j : ↥T => z j.val) hne'
  refine ⟨T, C, hc, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at hvol
  refine le_trans (sub_le_sub ?_ le_rfl) hvol
  exact (add_le_add_left hm _).trans_eq hs.symm

end CyclicData
end Schinzel
