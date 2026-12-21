module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-!
# Integral polynomial rows at a finite place

A common bound on the coefficients of a polynomial allows the whole
row to be divided by one scalar before evaluating at integral points.
-/

namespace Schinzel

open Polynomial Matrix

variable {K : Type*} [Field K]

/-- Lift a polynomial to the subring containing all its coefficients.
Evaluation commutes with the inclusion. -/
theorem lift_integral_row (R : Subring K) (p : K[X]) (hp : ∀ i : ℕ, p.coeff i ∈ R) :
    ∃ q : Polynomial R, ∀ x : R, (↑(q.eval x) : K) = p.eval (↑x : K) := by
  have hl : p ∈ lifts R.subtype :=
    (lifts_iff_coeff_lifts p).mpr fun i => ⟨⟨p.coeff i, hp i⟩, rfl⟩
  obtain ⟨q, rfl⟩ := (mem_lifts p).mp hl
  exact ⟨q, fun x => (eval_map_apply (p := q) R.subtype x).symm⟩

/-- The closed unit ball of a nonarchimedean absolute value. -/
def finiteBall (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) : Subring K where
  carrier := {x | v x ≤ 1}
  zero_mem' := by change v 0 ≤ 1; rw [map_zero]; exact zero_le_one
  one_mem' := (map_one v).le
  add_mem' {x y} hx hy := (hv x y).trans (max_le hx hy)
  neg_mem' {x} hx := (v.map_neg x).trans_le hx
  mul_mem' {x y} hx hy := by
    change v (x * y) ≤ 1
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hx (v.nonneg y)).trans ((one_mul _).trans_le hy)

/-- Dividing all coefficients by a nonzero common majorant gives a
polynomial over the closed unit ball, with the expected evaluations. -/
theorem scaled_integral_row (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (c : K) (hc : c ≠ 0) (p : K[X]) (hp : ∀ i : ℕ, v (p.coeff i) ≤ v c) :
    ∃ q : Polynomial (finiteBall v hv), ∀ x : finiteBall v hv,
      (↑(q.eval x) : K) = c⁻¹ * p.eval (↑x : K) := by
  have h (i : ℕ) : (C c⁻¹ * p).coeff i ∈ finiteBall v hv := by
    change v ((C c⁻¹ * p).coeff i) ≤ 1
    rw [coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ (v.pos hc), mul_one]
    exact hp i
  obtain ⟨q, hq⟩ := lift_integral_row (finiteBall v hv) (C c⁻¹ * p) h
  exact ⟨q, fun x => by rw [hq x, eval_mul, eval_C]⟩

end Schinzel
