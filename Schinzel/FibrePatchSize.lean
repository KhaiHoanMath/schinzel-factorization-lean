module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Schinzel.FibrePatchPairs

@[expose] public section

/-!
# Quantitative cost of the patch exclusions

The coarse loss is controlled by Lw and L/B. The endpoint loss is
controlled by η/u and 1/(Bu). Keeping those four inequalities separate
makes the counting argument independent of the choice of powers.
-/

namespace Schinzel.Grid
open Real

variable {J K B n L : ℕ} {d e u w η ε C : ℝ}

private theorem coarse_cost {S : ℝ} (hw : 0 < w) (hd : 0 < d) (hd' : d ≤ 2*w)
    (hC : 0 ≤ C) (hs : S ≤ C*n*L) (h₁ : L*w ≤ ε) (h₂ : (L:ℝ) ≤ B*ε) :
    S * (B*d / (2*π) + 1) ≤ 2*C*n*B*ε := by
  have h : B*d / (2*π) ≤ B*w := by
    rw [div_le_iff₀ two_pi_pos]
    have h₃ := mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) B)
    have h₄ := mul_le_mul_of_nonneg_left (by linarith [pi_gt_three] : 1 ≤ π)
      (by positivity : (0:ℝ) ≤ B*w)
    linarith
  have hh : (L:ℝ) * (B*d / (2*π) + 1) ≤ 2*B*ε := by
    have h₃ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) L)
    have h₄ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) B)
    linarith
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ B*d / (2*π) + 1)).trans ?_
  rw [mul_assoc (C*n)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ C*n)).trans_eq (by ring)

private theorem endpoint_cost (hu : 0 < u) (hη : 0 ≤ η) (he : u ≤ e)
    (hde : K*e = d) (hj : J*d = 2*π)
    (h₁ : η ≤ ε*u) (h₂ : 1 ≤ B*ε*u) :
    (J:ℝ) * K * (n * (2 * (B * (4*η) / (2*π) + 1))) ≤ (8 + 4*π)*n*B*ε := by
  have hp : (J:ℝ) * K * u ≤ 2*π := by
    rw [← hj, ← hde, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hA := mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ (n:ℝ) * (2 * (B * (4*η) / (2*π) + 1)))
  apply le_of_mul_le_mul_right _ hu
  rw [mul_right_comm ((J:ℝ)*K)]
  refine hA.trans ?_
  have hB := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (n:ℝ) * B)
  have hC := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (n:ℝ) * π)
  rw [show 2*π * ((n:ℝ) * (2 * (B * (4*η) / (2*π) + 1))) = 8*n*B*η + 4*n*π by
    field_simp
    ring]
  linarith only [hB, hC]

variable [NeZero B]

theorem patchGridPairs_card (n : ℕ) (b : ℕ → ℕ)
    (hd : 0 < d) (hw : 0 < w) (hd' : d ≤ 2*w)
    (hu : 0 < u) (hη : 0 ≤ η) (he : u ≤ e) (hde : K*e = d) (hj : J*d = 2*π)
    (hC : 0 ≤ C) (hb : ((∑ i ∈ Finset.range J, b i : ℕ) : ℝ) ≤ C*n*L)
    (hlw : L*w ≤ ε) (hl : (L:ℝ) ≤ B*ε) (hηu : η ≤ ε*u) (hbu : 1 ≤ B*ε*u) :
    (1 - (2*C + 8 + 4*π)*ε)*n*B ≤ ((patchGridPairs B J K n b d e η).card : ℝ) := by
  rw [Nat.cast_sum] at hb
  have hloss := (patchGridPairs_loss (B := B) n b hd (hu.trans_le he) hde hj hη).trans
    (add_le_add (coarse_cost hw hd hd' hC hb hlw hl)
      (endpoint_cost hu hη he hde hj hηu hbu))
  have hcard := Finset.card_add_card_compl (patchGridPairs B J K n b d e η)
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at hcard
  have hcard' := congrArg (Nat.cast : ℕ → ℝ) hcard
  rw [Nat.cast_add, Nat.cast_mul] at hcard'
  linarith only [hloss, hcard']

end Schinzel.Grid
