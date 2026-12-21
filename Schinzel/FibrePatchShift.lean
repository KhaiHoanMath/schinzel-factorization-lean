module

public import Schinzel.FibrePatchApproximation
public import Schinzel.IndexedRows

@[expose] public section

/-!
# Recovering the shifted entries of the sheet matrix

The upper bound holds before deleting any columns. It controls the
error introduced by multiplying a common Laurent approximation by
the sheet character and an extra power of the root.
-/

namespace Schinzel.IndexedDivisor
open Polynomial Real NumberField Metric Grid

variable {K : Type*} [Field K] [NumberField K] {F G : Polynomial (K[X])} {H : K[X]}
    {B L n d P q : ℕ} {A τ M C₀ : ℝ} {v : InfinitePlace K}
    (D : IndexedDivisor F G H B L n d M C₀ v)

theorem shift_bound (hL : 0 < L) (hM : 12 ≤ M) (hB : (L:ℝ)*M^6 ≤ B)
    (j : ↥D.T) {r : ℕ} (hr : r ≤ B) :
    ‖D.z j ^ r‖ ≤ exp (M + π + 1) := by
  let w := 1 / ((L:ℝ)*M)
  let u := w / M^2
  let η := u/M
  have hs : PatchScales L B M w u η := patch_scales hL hM hB
  obtain ⟨ha, ho, _, _, _, _, _, _, _, he⟩ := D.geometry
  have hr' : D.ε / 2 + η ≤ 3*u := by linarith only [hs.margin_le, hs.patch_pos, he]
  have hb := ha.radial_bound ho hs.margin_pos.le hr' (D.label j)
  rw [← D.agree j, norm_pow, fibreExp, Complex.norm_exp, Complex.mul_I_re, ← exp_nat_mul]
  exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (neg_le_abs _)
    (Nat.cast_nonneg r)).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr)
      (abs_nonneg _)).trans hb))

theorem shift_approximation [NeZero q] (hL : 0 < L) (hM : 12 ≤ M)
    (hB : (L:ℝ)*M^6 ≤ B) {l : ℕ} (hl : l ≤ B) (j : ↥D.T) (a : ZMod q)
    (p : Fin (2*P+1) → ℂ) {y : ℂ} (hτ : τ + M + π + 1 ≤ A)
    (hy : ‖y - fibreLaurent p (D.z j)‖ ≤ exp (-A)) :
    ‖D.z j ^ l * sheetCharacter a (D.label j).val.2 * y -
      ∑ k, (sheetCharacter a (D.label j).val.2 * p k) *
        D.z j ^ ((l:ℤ) + k.val - P)‖ ≤ exp (-τ) := by
  let χ := sheetCharacter a (D.label j).val.2
  have he : ∑ k, (χ * p k) * D.z j ^ ((l:ℤ) + k.val - P) =
      D.z j ^ l * χ * fibreLaurent p (D.z j) := by
    rw [fibreLaurent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_sub_assoc, zpow_add₀ (D.nonzero j), zpow_natCast]
    ring
  unfold χ at he
  rw [he, ← mul_sub, norm_mul, norm_mul, norm_sheetCharacter, mul_one]
  refine (mul_le_mul (D.shift_bound hL hM hB j hl) hy (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [hτ]

end Schinzel.IndexedDivisor
