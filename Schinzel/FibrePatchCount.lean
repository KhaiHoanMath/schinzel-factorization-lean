module

public import Schinzel.GridEquation
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Counting grid points in angular windows

We use the representatives 0,…,B−1. A closed window of angular length
s contains at most Bs/(2π) + 1 of these points, including when its
endpoints extend outside the chosen period.
-/

namespace Schinzel.Grid
open Real

variable {B : ℕ} [NeZero B] {a b : ℝ}

theorem fibre_gridAngle_mem (k : ZMod B) : 0 ≤ gridAngle k ∧ gridAngle k < 2 * π := by
  have hb : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos _)
  unfold gridAngle
  exact ⟨by positivity, (div_lt_iff₀ hb).mpr
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr k.val_lt) two_pi_pos)⟩

theorem fibre_grid_count (s : Finset (ZMod B)) (hab : a ≤ b)
    (h : ∀ k ∈ s, a ≤ gridAngle k ∧ gridAngle k ≤ b) :
    (s.card : ℝ) ≤ B * (b-a) / (2*π) + 1 := by
  have hb : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos _)
  by_cases hs : s.Nonempty
  · let S := s.image ZMod.val
    have hs' : S.Nonempty := hs.image _
    let m := S.min' hs'
    let M := S.max' hs'
    have hsub : S ⊆ Finset.Icc m M :=
      fun i hi => Finset.mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
    have hcard : s.card ≤ (Finset.Icc m M).card :=
      (Finset.card_image_of_injective _ (ZMod.val_injective B)).symm.trans_le
        (Finset.card_le_card hsub)
    rw [Nat.card_Icc] at hcard
    have hm : m ≤ M := S.le_max' _ (S.min'_mem hs')
    have hc : (s.card : ℝ) + m ≤ M + (1 : ℝ) :=
      by exact_mod_cast (show s.card + m ≤ M + 1 by omega)
    have hmem (i : ℕ) (hi : i ∈ S) : a * B ≤ 2 * π * i ∧ 2 * π * i ≤ b * B := by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨(le_div_iff₀ hb).mp (h k hk).1, (div_le_iff₀ hb).mp (h k hk).2⟩
    rw [← sub_le_iff_le_add, le_div_iff₀ two_pi_pos]
    linarith only [(hmem m (S.min'_mem hs')).1, (hmem M (S.max'_mem hs')).2,
      mul_le_mul_of_nonneg_left hc two_pi_pos.le]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.cast_zero]
    exact add_nonneg (div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hab)) two_pi_pos.le)
      zero_le_one

end Schinzel.Grid
