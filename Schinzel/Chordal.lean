module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.Basic

@[expose] public section

/-!
# The chordal distance in affine coordinates

On the closed unit ball, use the affine coordinate. Outside this ball
use the inverse coordinate. At a nonarchimedean place the distance
between the two regions is one.
-/

namespace Schinzel

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ)

noncomputable def chordal (x y : K) : ℝ :=
  v (y - x) / (max 1 (v x) * max 1 (v y))

theorem chordal_comm (x y : K) : chordal v x y = chordal v y x := by
  rw [chordal, chordal, v.map_sub y x, mul_comm]

theorem chordal_small {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    chordal v x y = v (y - x) := by
  rw [chordal, max_eq_left hx, max_eq_left hy, one_mul, div_one]

theorem chordal_large {x y : K} (hx : 1 < v x) (hy : 1 < v y) :
    chordal v x y = v (y⁻¹ - x⁻¹) := by
  have hx' : x ≠ 0 := fun h => (zero_lt_one.trans hx).ne' (h ▸ map_zero v)
  have hy' : y ≠ 0 := fun h => (zero_lt_one.trans hy).ne' (h ▸ map_zero v)
  rw [chordal, max_eq_right hx.le, max_eq_right hy.le, inv_sub_inv hy' hx',
    map_div₀, map_mul, v.map_sub x y, mul_comm]

theorem chordal_cross (hv : IsNonarchimedean v) {x y : K} (hx : v x ≤ 1) (hy : 1 < v y) :
    chordal v x y = 1 := by
  have h : v (-x) < v y := by rw [v.map_neg]; exact hx.trans_lt hy
  rw [chordal, max_eq_left hx, max_eq_right hy.le, one_mul, sub_eq_add_neg,
    hv.add_eq_left_of_lt v.map_neg h, div_self (zero_lt_one.trans hy).ne']

end Schinzel
