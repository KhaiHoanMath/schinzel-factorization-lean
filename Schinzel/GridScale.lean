module

public import Schinzel.GridSheetConclusion
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# One choice of the bandwidth

With P = Q^40 the cost of the correction is O(nB / Q^37). The other
loss terms are displayed separately. Only an explicit upper bound for
the aggregate error is needed to exclude a smaller factor.
-/

namespace Schinzel.Grid
open Real Finset
variable {n B Q : ℕ} [NeZero n] [NeZero B] {I : Fin n → Finset (ZMod B)} {d E Δ : ℝ}

theorem phaseCost_pow (n B : ℕ) (hQ : 0 < Q) :
    phaseCost n B Q (Q^40) ≤ 25 * n * B / (Q:ℝ)^37 := by
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hp : 2 + 2 * π * Q ≤ 10 * (Q:ℝ) := by
    linarith only [hq, mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg (α := ℝ) Q)]
  rw [phaseCost, Nat.cast_pow]
  calc
    _ ≤ (n:ℝ) * B * Q * ((10 * (Q:ℝ))^2 / (4 * (Q:ℝ)^40)) := by gcongr
    _ = _ := by
      have hz : (Q:ℝ) ≠ 0 := by positivity
      field_simp
      ring

omit [NeZero B] [NeZero n] in
/-- A uniform bound on the combined error after fixing P. -/
theorem sheetBound_le (hQ : 0 < Q) (hN : (n:ℝ)*B ≤ (Q:ℝ)^35 * Δ)
    (he : (Q:ℝ)^2 * E ≤ Δ) :
    sheetBound n B Q (Q^40) E Δ ≤ 73*Δ := by
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have h := mul_le_mul_of_nonneg_left (phaseCost_pow n B hQ) (sq_nonneg (Q:ℝ))
  have ht : (Q:ℝ)^2 * (25 * n * B / (Q:ℝ)^37) ≤ 25 * Δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left hN (show 0 ≤ 25*(Q:ℝ)^2 by positivity) using 1 <;> ring
  unfold sheetBound sheetError
  linarith only [he, h.trans ht]

theorem SheetBounds.excludes_half (h : SheetBounds I Q d E Δ)
    (hQ : 0 < Q) (hB : 6*Q^42 ≤ B) (hlog : 16*log 4 ≤ log Q) (hd : 0 < d)
    {L : ℝ} (hL : 2*L ≤ (n:ℝ)*B)
    (hN : (n:ℝ)*B ≤ (Q:ℝ)^35 * Δ) (he : (Q:ℝ)^2*E ≤ Δ)
    (hΔ : 25550*Δ ≤ d*log Q) :
    (n:ℝ)*B + L < 2*d := by
  have hc : Q^3 ≤ Q^42 := Nat.pow_le_pow_right hQ (by decide)
  refine h.excludes_smaller_factor hQ (by omega) (P := Q^40) (by positivity)
    ?_ hlog hd hL ?_
  · convert hB using 1
    ring
  · linarith only [sheetBound_le hQ hN he, hΔ]

end Schinzel.Grid
