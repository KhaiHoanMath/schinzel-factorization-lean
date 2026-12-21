module

public import Schinzel.UpperTruncation
public import Schinzel.LowerTruncation
public import Schinzel.RowBound

@[expose] public section

/-!
# The two expressions for a truncation

For a root x of P, divide the identity P(x) = 0 by x^k and use
either side of the cut at k. This supplies the same bound at every
root, regardless of its absolute value.
-/

namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {P : K[X]} {x : K}

theorem truncation_at_root (hx : x ≠ 0) (hz : P.eval x = 0) (k : ℕ) :
    (lowerCut P k).eval x⁻¹ = (upperCut P k).eval x := by
  induction k with
  | zero => rw [lowerCut_zero, upperCut_zero, eval_zero, hz]
  | succ k ih =>
    have h := congrArg (eval x) (divX_mul_X_add (upperCut P k))
    rw [eval_add, eval_mul, eval_X, eval_C, upperCut_coeff, zero_add] at h
    rw [lowerCut_succ, eval_mul, eval_sub, eval_C, eval_X, ih, upperCut_succ,
      ← h, add_sub_cancel_right, mul_inv_cancel_right₀ hx]

theorem lowerCut_support (P : K[X]) (k : ℕ) {i : ℕ} (hi : i ∈ (lowerCut P k).support) :
    0 < i ∧ i ≤ k := by
  by_contra hn
  exact (mem_support_iff.mp hi) (by rw [lowerCut_coeff, ite_eq_right hn])

theorem truncation_eval_bound (v : AbsoluteValue K ℝ) (hx : x ≠ 0) (hz : P.eval x = 0)
    (k : ℕ) : v ((upperCut P k).eval x) ≤ ∑ i ∈ P.support, v (P.coeff i) := by
  by_cases hv : v x ≤ 1
  · exact row_eval_bound v P _ x hv (fun i => i + k)
      (fun _ _ _ _ he => Nat.add_right_cancel he) (fun i _ => by rw [upperCut_coeff])
  rw [← truncation_at_root hx hz k]
  have hle : v x⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_ge hv)
  apply row_eval_bound v P _ _ hle (fun i => k - i)
  · intro i hi j hj he
    have h₁ := (lowerCut_support P k hi).2
    have h₂ := (lowerCut_support P k hj).2
    change k - i = k - j at he
    omega
  intro i hi
  rw [lowerCut_coeff, ite_eq_left (lowerCut_support P k hi), v.map_neg]

theorem lowerCut_bound (v : AbsoluteValue K ℝ) {c : K} (h : ∀ i, v (P.coeff i) ≤ v c)
    (k i : ℕ) : v ((lowerCut P k).coeff i) ≤ v c := by
  rw [lowerCut_coeff]
  split
  · rw [v.map_neg]
    exact h _
  · rw [map_zero]
    exact v.nonneg _

end Schinzel
