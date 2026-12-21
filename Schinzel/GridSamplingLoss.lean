module

public import Schinzel.GridSamplingResidue
public import Schinzel.GridRoundedSheets

@[expose] public section

/-!
# The low-frequency loss due to completion

The omitted grid points and added points may overlap. Each is sampled
separately before applying Parseval in the sheet index. The factor q
there cancels the denominator in the scale B/q.
-/

namespace Schinzel.Grid
open Finset

variable {B n q R : ℕ} [NeZero B] [NeZero q] {ι : Type*}

theorem omitted_coeff_bound (hq : q ≤ B) (h : ZMod q) {I O : Finset (ZMod B)}
    (hO : O ⊆ gridSheet I h) :
    (∑ j ∈ low B q, ‖coeff O j‖^2) ≤ 360 * ((B : ℝ) / q) * O.card := by
  simpa only [circleCoeff_grid, Nat.cast_one, mul_one] using
    circleCoeff_bound hq (gridTurn_occupancy h hO) (fun i _ k _ => gridTurn_span i k)

theorem low_sheet_loss (hq : q ≤ B) (h : ZMod q) {I O : Finset (ZMod B)}
    (hO : O ⊆ gridSheet I h) {A : Finset ι} {x : ι → ℝ}
    (ho : ArcOccupancy A x ((B : ℝ) / q) R)
    (hs : ∀ i ∈ A, ∀ k ∈ A, |x i - x k| ≤ 1)
    (z : ZMod B → ℂ) (hz : ∀ j ∈ low B q,
      z j = coeff (gridSheet I h \ O) j + circleCoeff A x j) :
    (∑ j ∈ low B q, ‖coeff (gridSheet I h) j - z j‖^2) ≤
      720 * ((B : ℝ) / q) * ((O.card : ℝ) + R * (A.card : ℝ)) := by
  have hd (j : ZMod B) (hj : j ∈ low B q) :
      ‖coeff (gridSheet I h) j - z j‖^2 ≤ 2 * ‖coeff O j‖^2 + 2 * ‖circleCoeff A x j‖^2 := by
    have he : coeff (gridSheet I h \ O) j + coeff O j = coeff (gridSheet I h) j :=
      sum_sdiff hO
    rw [hz j hj, ← he, add_sub_add_left_eq_sub]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (coeff O j) (circleCoeff A x j)) 2,
      sq_nonneg (‖coeff O j‖ - ‖circleCoeff A x j‖)]
  refine (sum_le_sum hd).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [omitted_coeff_bound hq h hO, circleCoeff_bound hq ho hs]

/-- The loss term of the frequency comparison. The constant R is a
uniform upper bound on occupancy of the added points on one sheet. -/
theorem sheetLoss_le (hq : q ≤ B) (I : Fin n → Finset (ZMod B))
    (z : Fin n → ZMod q → ZMod B → ℂ)
    (O : Fin n → ZMod q → Finset (ZMod B))
    (A : Fin n → ZMod q → Finset ι) (x : Fin n → ZMod q → ι → ℝ)
    (hO : ∀ i h, O i h ⊆ gridSheet (I i) h)
    (ho : ∀ i h, ArcOccupancy (A i h) (x i h) ((B : ℝ) / q) R)
    (hs : ∀ i h, ∀ k ∈ A i h, ∀ l ∈ A i h, |x i h k - x i h l| ≤ 1)
    (hz : ∀ i h, ∀ j ∈ low B q,
      z i h j = coeff (gridSheet (I i) h \ O i h) j + circleCoeff (A i h) (x i h) j) :
    sheetLoss I z ≤ 720 * (B : ℝ) *
      ∑ i, ∑ h, (((O i h).card : ℝ) + R * ((A i h).card : ℝ)) := by
  have hh := fun i h => low_sheet_loss hq h (hO i h) (ho i h) (hs i h) (z i h) (hz i h)
  rw [sheetLoss]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => sum_le_sum fun h _ => hh i h) (Nat.cast_nonneg _)).trans_eq ?_
  simp_rw [← mul_sum]
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp

end Schinzel.Grid
