module

public import Schinzel.ArchHeights
public import Schinzel.RamHeightTorus

@[expose] public section

/-!
# Heights after a change of torus coordinates

The determinant pencil estimates the weighted sum B h(X) + C h(Y).
A character of bidegree at most (B,C) costs at most this sum.
Inverting the unimodular change of variables gives the corresponding
bounds for the old coordinates, with a separate scale for each.
-/

noncomputable section
namespace Schinzel.Critical.Chart
open Finset

variable {K α ι J : Type*} [Field K] [NumberField K] [Fintype α]
    {s : Finset ι} {a b : ι → ℤ} {B C : ℕ} (D : Chart s a b B C)
    {t u : α → K} {V R : ℝ}

theorem character_height (x y : K) {m n : ℤ}
    (hm : (m.natAbs : ℝ) ≤ V * B) (hn : (n.natAbs : ℝ) ≤ V * C) :
    pointHeight (x ^ m * y ^ n) ≤
      V * (B * pointHeight x + C * pointHeight y) := by
  refine (Arch.height_mul _ _).trans ?_
  rw [Arch.height_zpow, Arch.height_zpow, mul_add, ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hm (pointHeight_nonneg _))
    (mul_le_mul_of_nonneg_right hn (pointHeight_nonneg _))

theorem sum_character_height {m n : ℤ} (hV : 0 ≤ V)
    (hm : (m.natAbs : ℝ) ≤ V * B) (hn : (n.natAbs : ℝ) ≤ V * C)
    (hR : ∑ r, ((B:ℝ) * pointHeight (D.X (t r) (u r)) +
      (C:ℝ) * pointHeight (D.Y (t r) (u r))) ≤ R) :
    ∑ r, pointHeight (D.X (t r) (u r) ^ m * D.Y (t r) (u r) ^ n) ≤ V * R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hR hV)
  rw [mul_sum]
  exact sum_le_sum fun _ _ ↦ character_height _ _ hm hn

/-- The cost for all original torus coordinates. -/
theorem sum_coordinate_height (I : Finset J) (m n : J → ℤ)
    (hm : ∀ j ∈ I, (m j).natAbs ≤ B) (hn : ∀ j ∈ I, (n j).natAbs ≤ C)
    (hR : ∑ r, ((B:ℝ) * pointHeight (D.X (t r) (u r)) +
      (C:ℝ) * pointHeight (D.Y (t r) (u r))) ≤ R) :
    ∑ r, ∑ j ∈ I, pointHeight (D.X (t r) (u r) ^ m j * D.Y (t r) (u r) ^ n j) ≤
      (I.card:ℝ) * R := by
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j hj ↦ ?_
  exact (D.sum_character_height (V := 1) (m := m j) (n := n j) zero_le_one
    (by rw [one_mul]; exact Nat.cast_le.mpr (hm j hj))
    (by rw [one_mul]; exact Nat.cast_le.mpr (hn j hj)) hR).trans_eq (one_mul _)

private theorem abs_det : (D.u*D.z-D.v*D.w).natAbs = 1 := by
  rcases D.det with h|h <;> rw [h] <;> rfl

/-- The original parameter T. -/
theorem sum_T_height (ht : ∀ r, t r ≠ 0) (hu : ∀ r, u r ≠ 0)
    (hV : 0 ≤ V) (hz : (D.z.natAbs : ℝ) ≤ V * B) (hw : (D.w.natAbs : ℝ) ≤ V * C)
    (hR : ∑ r, ((B:ℝ) * pointHeight (D.X (t r) (u r)) +
      (C:ℝ) * pointHeight (D.Y (t r) (u r))) ≤ R) :
    ∑ r, pointHeight (t r) ≤ V * R := by
  have h := D.sum_character_height (m := D.z * (D.u*D.z-D.v*D.w))
    (n := -D.w * (D.u*D.z-D.v*D.w)) hV
    (by simpa [Int.natAbs_mul, D.abs_det] using hz)
    (by simpa [Int.natAbs_mul, D.abs_det] using hw) hR
  simpa only [D.inv_X (ht _) (hu _)] using h

/-- The omitted character S. Only its ordinary height pays the scale V. -/
theorem sum_S_height (ht : ∀ r, t r ≠ 0) (hu : ∀ r, u r ≠ 0)
    (hV : 0 ≤ V) (hv : (D.v.natAbs : ℝ) ≤ V * B) (hx : (D.u.natAbs : ℝ) ≤ V * C)
    (hR : ∑ r, ((B:ℝ) * pointHeight (D.X (t r) (u r)) +
      (C:ℝ) * pointHeight (D.Y (t r) (u r))) ≤ R) :
    ∑ r, pointHeight (u r) ≤ V * R := by
  have h := D.sum_character_height (m := -D.v * (D.u*D.z-D.v*D.w))
    (n := D.u * (D.u*D.z-D.v*D.w)) hV
    (by simpa [Int.natAbs_mul, D.abs_det] using hv)
    (by simpa [Int.natAbs_mul, D.abs_det] using hx) hR
  simpa only [D.inv_Y (ht _) (hu _)] using h

end Schinzel.Critical.Chart
