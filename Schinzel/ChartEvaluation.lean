module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-! # Polynomial evaluation rows over a commutative ring -/

namespace Schinzel

open Polynomial Matrix

/-- The first `n` power rows span every polynomial evaluation row at `n`
points. Reduction modulo the monic product of the linear factors works
even for repeated points and rings with zero divisors. -/
theorem evaluation_row {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (f : R[X]) :
    ∃ c : Fin n → R, ∀ j : Fin n, (∑ i : Fin n, c i * x j ^ (i : ℕ)) = f.eval (x j) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, fun _ => Subsingleton.elim _ _⟩
  let q := ∏ i, (X - C (x i))
  have hm : q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)
  have hd : (f %ₘ q).degree < n := by
    refine (degree_modByMonic_lt f hm).trans_le ?_
    unfold q
    exact (degree_prod_le _ _).trans (by simp)
  refine ⟨fun i => (f %ₘ q).coeff i, fun j => ?_⟩
  have hz : q.eval (x j) = 0 := by
    unfold q
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  calc
    _ = (f %ₘ q).eval (x j) := by
      rw [eval_eq_sum]
      exact Polynomial.sum_fin (fun i a => a * x j ^ i) (fun _ => zero_mul _) hd
    _ = f.eval (x j) := by
      rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, hz, zero_mul, sub_zero]

end Schinzel
