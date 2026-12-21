module

public import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

/-! # Upper truncations of a polynomial -/

namespace Schinzel
open Polynomial

variable {K : Type*} [Semiring K]

/-- Delete the terms of degree below `k` and shift the remaining
coefficients down by `k`. -/
noncomputable def upperCut (P : K[X]) (k : ℕ) : K[X] := divX^[k] P

@[simp] theorem upperCut_zero (P : K[X]) : upperCut P 0 = P := rfl

theorem upperCut_succ (P : K[X]) (k : ℕ) :
    upperCut P (k + 1) = divX (upperCut P k) :=
  Function.iterate_succ_apply' divX k P

theorem upperCut_coeff (P : K[X]) (k i : ℕ) :
    (upperCut P k).coeff i = P.coeff (i + k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [upperCut_succ, coeff_divX, ih, Nat.add_right_comm, Nat.add_assoc]

theorem upperCut_natDegree (P : K[X]) (k : ℕ) :
    (upperCut P k).natDegree = P.natDegree - k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [upperCut_succ, natDegree_divX_eq_natDegree_tsub_one, ih, Nat.sub_sub]

theorem upperCut_ne_zero {P : K[X]} (hp : P ≠ 0) {k : ℕ} (hk : k ≤ P.natDegree) :
    upperCut P k ≠ 0 := by
  intro h
  have e := upperCut_coeff P k (P.natDegree - k)
  rw [h, coeff_zero, Nat.sub_add_cancel hk] at e
  exact leadingCoeff_ne_zero.mpr hp e.symm

end Schinzel
