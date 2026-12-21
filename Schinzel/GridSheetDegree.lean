module

public import Schinzel.GridRoundedSheets

@[expose] public section

/-!
# From completed-sheet energies to the degree estimate

The hypotheses concern individual sheets, the difference from
the original point sets and the discrepancy of the label counts.
No frequency estimates for the rounded sums are assumed.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Filter Asymptotics Real
variable {B Q n q P : ℕ} [NeZero B]

def phaseCost (n B Q P : ℕ) : ℝ :=
  (n:ℝ)*B*Q*((2 + 2*π*Q)^2 / (4*P))

theorem phaseCost_nonneg (n B Q P : ℕ) : 0 ≤ phaseCost n B Q P := by
  unfold phaseCost
  positivity

omit [NeZero B] in
theorem phase_cost_le (n P : ℕ) (hq : q ≤ Q) :
    2*(n:ℝ)*q*roundCost B q P ≤ B * phaseCost n B Q P := by
  have h : (q:ℝ) ≤ Q := by exact_mod_cast hq
  calc
    _ ≤ 2*(n:ℝ)*Q*roundCost B Q P := by
      unfold roundCost
      gcongr
    _ = _ := by
      unfold roundCost phaseCost
      ring

/-- The loss includes the Parseval factor q. -/
structure SheetBounds (I : Fin n → Finset (ZMod B)) (Q : ℕ) (d E Δ : ℝ) : Prop where
  counts : discrepancy I d ≤ E
  nonneg : 0 ≤ Δ
  sheets : ∀ q : ℕ, [NeZero q] → q ≤ Q →
    ∃ z : Fin n → ZMod q → ZMod B → ℂ,
      (∀ i, ∃ m, ∀ h, z i h 0 = m) ∧ sheetLoss I z ≤ B * E ∧ sheetGain z ≤ Δ

def sheetError (n B Q P : ℕ) (E : ℝ) := phaseCost n B Q P + 16*E

def sheetBound (n B Q P : ℕ) (E Δ : ℝ) := (Q:ℝ)^2 * sheetError n B Q P E + 32*Δ

variable {I : Fin n → Finset (ZMod B)} {d E Δ : ℝ}

theorem SheetBounds.error_le (h : SheetBounds I Q d E Δ) (P : ℕ) :
    E ≤ sheetError n B Q P E := by
  have he := (show 0 ≤ discrepancy I d from sum_nonneg fun _ _ => abs_nonneg _).trans h.counts
  unfold sheetError
  linarith [phaseCost_nonneg n B Q P]

theorem roundError_le [NeZero q] (z : Fin n → ZMod q → ZMod B → ℂ)
    (hq : q ≤ Q) (hl : sheetLoss I z ≤ B * E) (P : ℕ) :
    roundError I z P ≤ B * sheetError n B Q P E := by
  unfold roundError sheetError
  linarith only [phase_cost_le (B := B) n P hq, hl]

theorem SheetBounds.covers (h : SheetBounds I Q d E Δ)
    (hB : 2*Q^3 ≤ B) (hp : 0 < P) (hP : 2*(3*P)*Q^2 ≤ B) :
    CoverEstimates I Q d (sheetError n B Q P E) (sheetBound n B Q P E Δ) := by
  have he := (show 0 ≤ discrepancy I d from sum_nonneg fun _ _ => abs_nonneg _).trans
    (h.counts.trans (h.error_le P))
  have hl : 32 * Δ ≤ sheetBound n B Q P E Δ :=
    le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) he)
  refine ⟨(mul_nonneg (by norm_num) h.nonneg).trans hl, h.counts.trans (h.error_le P), ?_, ?_⟩
  · intro q hq
    obtain ⟨hpos, ht⟩ := mem_smallOrders.mp hq
    let _ : NeZero q := ⟨hpos.ne'⟩
    have hu := (Nat.le_self_pow (by decide : 4 ≠ 0) q).trans ht
    obtain ⟨z, hz, h₁, h₂⟩ := h.sheets q hu
    refine (major_of_sheets I z hu hB hP hp hz).trans
      (add_le_add (roundError_le z hu h₁ P) ?_)
    have le := (mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 32 by norm_num)).trans hl
    convert div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) B))
      (Nat.cast_nonneg Q) using 1
    ring
  · intro q hpos hu
    let _ : NeZero q := ⟨hpos.ne'⟩
    obtain ⟨z, _, h₁, h₂⟩ := h.sheets q hu
    refine (minor_of_sheets I z (hpos.trans_le hu) hP hp).trans ?_
    apply add_le_add _ (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    have hne : (B:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne B
    refine (mul_le_mul_of_nonneg_left (roundError_le z hu h₁ P) (by positivity)).trans_eq ?_
    field_simp

end Schinzel.Grid
