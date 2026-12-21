module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! # A uniform bound for a row of polynomial evaluations -/

namespace Schinzel
open Polynomial

/-- A row formed from distinct coefficients of the original polynomial,
with their absolute values unchanged, is bounded on the unit ball by
the sum of the absolute values of the original coefficients. -/
theorem row_eval_bound {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (P Q : K[X])
    (x : K) (hx : v x ≤ 1) (f : ℕ → ℕ) (hi : Set.InjOn f Q.support)
    (he : ∀ i ∈ Q.support, v (Q.coeff i) = v (P.coeff (f i))) :
    v (Q.eval x) ≤ ∑ i ∈ P.support, v (P.coeff i) := by
  rw [eval_eq_sum, Polynomial.sum_def]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum_of_injOn f hi ?_ ?_ (fun _ _ _ => v.nonneg _))
  · intro j hj
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hj
    rw [mem_support_iff, ← v.pos_iff, ← he i hi']
    exact v.pos (mem_support_iff.mp hi')
  · intro i hi'
    rw [map_mul, map_pow, he i hi']
    exact mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg x) hx)

end Schinzel
