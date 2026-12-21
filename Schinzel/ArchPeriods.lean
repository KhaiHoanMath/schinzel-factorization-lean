module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Counting logarithms

Two logarithms of the same complex number differ by an integral
multiple of 2πi. Comparing with any one logarithm in a bounded
set puts all others in a single interval of integers.
-/

namespace Schinzel.Arch
open Finset Real

variable {κ : Type*} {u : Finset κ} {w : κ → ℂ} {S b : ℂ} {D : ℝ}

theorem period_count (hD : 0 ≤ D) (hb : b ≠ 0) (hi : Set.InjOn w u)
    (hw : ∀ i ∈ u, ‖b*w i‖ ≤ D ∧ Complex.exp (b*w i) = S) :
    (u.card:ℝ) ≤ 2*D + 1 := by
  rcases u.eq_empty_or_nonempty with he|⟨k,hk⟩
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  have h (i : κ) (h : i ∈ u) := Complex.exp_eq_exp_iff_exists_int.mp
    ((hw i h).2.trans (hw k hk).2.symm)
  choose! n hn using h
  have hbound (i : κ) (h : i ∈ u) : |(n i:ℝ)| ≤ D := by
    have he := sub_eq_iff_eq_add'.mpr (hn i h)
    have hl := norm_sub_le (b*w i) (b*w k)
    rw [he,norm_mul,Complex.norm_intCast,norm_mul,Complex.norm_I,mul_one,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg pi_pos.le,Complex.norm_ofNat] at hl
    linarith only [hl,(hw i h).1,(hw k hk).1,
      mul_le_mul_of_nonneg_left (show 1 ≤ π by linarith [pi_gt_three]) (abs_nonneg (n i:ℝ))]
  have hmap : Set.MapsTo n u (Icc (-⌊D⌋) ⌊D⌋ : Finset ℤ) := by
    intro i hi
    obtain ⟨hl,hr⟩ := abs_le.mp (hbound i hi)
    rw [mem_coe,mem_Icc,neg_le,Int.le_floor,Int.cast_neg,Int.le_floor]
    exact ⟨by linarith,hr⟩
  have hinj : Set.InjOn n u := by
    intro i hi' j hj' he
    apply hi hi' hj'
    apply mul_left_cancel₀ hb
    rw [hn i hi',hn j hj',he]
  have hcard := card_le_card_of_injOn n hmap hinj
  have hdf := Int.floor_nonneg.mpr hD
  have hcast : ((u.card:ℕ):ℤ) ≤ ⌊D⌋ + 1 - -⌊D⌋ := by
    rw [← Int.card_Icc_of_le _ _ (by omega)]
    exact_mod_cast hcard
  have hr : (u.card:ℝ) ≤ (⌊D⌋:ℝ) + 1 - -(⌊D⌋:ℝ) := by exact_mod_cast hcast
  linarith only [hr,Int.floor_le D]

end Schinzel.Arch
