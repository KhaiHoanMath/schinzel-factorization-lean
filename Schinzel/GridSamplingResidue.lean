module

public import Schinzel.GridSampling
public import Schinzel.GridConvolutionSheets
public import Schinzel.GridComparison

@[expose] public section

/-!
# Sampling on a residue class of the grid

Reduction modulo q uses integer representatives. Spacing in the real
interval between the endpoints is sufficient, even when q does not
divide B. The estimate includes the frequency zero.
-/

noncomputable section
namespace Schinzel.Grid
open Finset

variable {B q : ℕ} [NeZero B] [NeZero q] {ι : Type*}

/-- Grid angles in turns, with the cut at zero. -/
def gridTurn (k : ZMod B) : ℝ := (k.val : ℝ) / B

theorem gridTurn_span (k l : ZMod B) : |gridTurn k - gridTurn l| ≤ 1 := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  have h (i : ZMod B) : 0 ≤ gridTurn i ∧ gridTurn i ≤ 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hb.le, (div_le_one hb).mpr (Nat.cast_le.mpr i.val_lt.le)⟩
  exact abs_le.mpr (by constructor <;> linarith [h k, h l])

theorem unitTurn_grid (k : ZMod B) : unitTurn (gridTurn k) = ZMod.stdAddChar k := by
  have h : ZMod.stdAddChar (k.val : ZMod B) =
      Complex.exp (2 * Real.pi * Complex.I * k.val / B) := ZMod.toCircle_natCast _
  rw [ZMod.natCast_zmod_val] at h
  rw [h, unitTurn, gridTurn]
  congr 1
  push_cast
  ring

theorem unitTurn_grid_pow (k j : ZMod B) :
    unitTurn (gridTurn k) ^ j.valMinAbs = ZMod.stdAddChar (j * k) := by
  rw [unitTurn_grid, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, ZMod.coe_valMinAbs]

omit [NeZero B] [NeZero q] in
private theorem val_gap {k l : ZMod B} (h : (k.val : ZMod q) = l.val) (hk : k.val < l.val) :
    (q : ℝ) ≤ l.val - (k.val : ℝ) := by
  have hd : q ∣ l.val - k.val := (Nat.modEq_iff_dvd' hk.le).mp
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
  rw [← Nat.cast_sub hk.le]
  exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.sub_pos_of_lt hk) hd)

theorem gridTurn_gap {k l : ZMod B} (h : (k.val : ZMod q) = l.val) (hk : k ≠ l) :
    1 ≤ ((B : ℝ) / q) * |gridTurn k - gridTurn l| := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  rw [gridTurn, gridTurn, ← sub_div, abs_div, abs_of_pos hb,
    show (B : ℝ) / q * (|(k.val : ℝ) - l.val| / B) = |(k.val : ℝ) - l.val| / q by field_simp,
    one_le_div hq]
  rcases lt_or_gt_of_ne ((ZMod.val_injective B).ne hk) with hh | hh
  · rw [abs_sub_comm]
    exact (val_gap h hh).trans (le_abs_self _)
  · exact (val_gap h.symm hh).trans (le_abs_self _)

theorem gridTurn_occupancy (h : ZMod q) {I O : Finset (ZMod B)}
    (hO : O ⊆ gridSheet I h) : ArcOccupancy O gridTurn ((B : ℝ) / q) 1 :=
  arcOccupancy_of_separated fun _ hk _ hl =>
    gridTurn_gap (((mem_filter.mp (hO hk)).2).trans (mem_filter.mp (hO hl)).2.symm)

def circleCoeff (A : Finset ι) (x : ι → ℝ) (j : ZMod B) : ℂ :=
  ∑ i ∈ A, unitTurn (x i) ^ j.valMinAbs

theorem circleCoeff_grid (O : Finset (ZMod B)) (j : ZMod B) :
    circleCoeff O gridTurn j = coeff O j :=
  sum_congr rfl fun k _ => unitTurn_grid_pow k j

theorem circleCoeff_bound (hq : q ≤ B) {R : ℕ} {A : Finset ι} {x : ι → ℝ}
    (ho : ArcOccupancy A x ((B : ℝ) / q) R)
    (hs : ∀ i ∈ A, ∀ k ∈ A, |x i - x k| ≤ 1) :
    (∑ j ∈ low B q, ‖circleCoeff A x j‖^2) ≤
      360 * (R : ℝ) * ((B : ℝ) / q) * A.card := by
  let J := 2*B/q
  have hq' := NeZero.pos q
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq'
  have hM := (one_le_div hqr).mpr (Nat.cast_le.mpr hq)
  have hJ : (J : ℝ) ≤ 3 * ((B : ℝ) / q) := by
    rw [← mul_div_assoc, le_div_iff₀ hqr]
    exact_mod_cast (Nat.div_mul_le_self (2*B) q).trans
      (Nat.mul_le_mul_right B (by decide : 2 ≤ 3))
  have hi : (low B q).image ZMod.valMinAbs ⊆ Icc (-(J : ℤ)) J := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    have hr : j.valMinAbs.natAbs ≤ J := (Nat.le_div_iff_mul_le hq').mpr
      ((Nat.mul_comm ..).le.trans (mem_filter.mp hj).2)
    rw [mem_Icc]
    omega
  have hd := dual_sampling ho hs hM hJ (fun _ => 1)
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hi
    (fun _ _ _ => sq_nonneg _)).trans (hd.trans_eq ?_))
  · rw [sum_image ZMod.injective_valMinAbs.injOn]
    simp only [sheetSum, circleCoeff, Function.comp_apply, one_mul, le_refl]
  · simp

end Schinzel.Grid
