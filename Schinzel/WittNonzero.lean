module

public import Schinzel.WittTriangle
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-!
# Nonsingularity of the derivative matrix

A nonzero left kernel gives a differential relation with a largest
nonzero coefficient. Applying further derivatives to it propagates
any right kernel vector from the first d+1 rows to all rows.
-/
namespace Schinzel.Witt

noncomputable section
open MvPolynomial Schinzel.Auxiliary

variable {k : Type*} [Field k] {p d : ℕ} {P : MvPolynomial Bool k}

local notation "φ" => Polynomial.aeval (X false : MvPolynomial Bool k)

/-- Differentiation of a coefficient involves no Z. -/
private lemma deriv_coeff (p : ℕ) (a : Polynomial k) :
    deriv k p (φ a) = φ (Polynomial.derivative a) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial n a =>
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      Polynomial.aeval_monomial, algebraMap_eq, deriv_apply]
    simp
    ring

/-- Under a linear test annihilating the lower rows, only the leading
term of the iterated product rule survives. -/
private lemma test_product (p : ℕ) (L : MvPolynomial Bool k →+ Polynomial k)
    (hL : ∀ (a : Polynomial k) Q, L (φ a * Q) = a * L Q)
    (P : MvPolynomial Bool k) (t i : ℕ) (a : Polynomial k)
    (h : ∀ m < i+t, L ((deriv k p)^[m] P) = 0) :
    L ((deriv k p)^[t] (φ a * (deriv k p)^[i] P)) =
      a * L ((deriv k p)^[i+t] P) := by
  induction t generalizing i a with
  | zero => exact hL _ _
  | succ t ih =>
    rw [Function.iterate_succ_apply, deriv_mul, deriv_coeff,
      ← Function.iterate_succ_apply' (deriv k p) i P, iterate_map_add, map_add,
      ih i _ (fun m hm => h m (by omega)), h (i+t) (by omega),
      mul_zero, zero_add, ih (i+1) _ (fun m hm => h m (by omega))]
    rw [show i+1+t = i+t.succ by omega]

/-- A relation with polynomial coefficients among the first d+1 rows
propagates every common annihilator of those rows to the entire sequence. -/
theorem propagate (P : MvPolynomial Bool k) (p : ℕ)
    (L : MvPolynomial Bool k →+ Polynomial k)
    (hL : ∀ (a : Polynomial k) Q, L (φ a * Q) = a * L Q)
    (a : Fin (d+1) → Polynomial k) (ha : a ≠ 0)
    (hrel : ∑ i, φ (a i) * (deriv k p)^[i.val] P = 0)
    (h : ∀ i : Fin (d+1), L ((deriv k p)^[i.val] P) = 0) :
    ∀ n : ℕ, L ((deriv k p)^[n] P) = 0 := by
  classical
  let s := Finset.univ.filter (fun i => a i ≠ 0)
  have hs : s.Nonempty := by
    by_contra he
    apply ha
    funext i
    by_contra hi
    exact he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let m := s.max' hs
  have hm : a m ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnd : n < d + 1
    · exact h ⟨n, hnd⟩
    let t := n - m.val
    have hmt : m.val + t = n := by dsimp [t]; omega
    have hh := congrArg (fun Q => L ((deriv k p)^[t] Q)) hrel
    change L ((deriv k p)^[t] (∑ i, φ (a i) * (deriv k p)^[i.val] P)) =
      L ((deriv k p)^[t] 0) at hh
    rw [iterate_map_zero, map_zero, ← pow_apply_eq_iterate, map_sum, map_sum,
      Fintype.sum_eq_single m] at hh
    · rw [pow_apply_eq_iterate, test_product p L hL P t m.val _
        (fun r hr => ih r (by omega)), hmt] at hh
      exact (mul_eq_zero.mp hh).resolve_left hm
    · intro i hi
      by_cases hai : a i = 0
      · simp [hai]
      have him : i < m := lt_of_le_of_ne
        (Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩)) hi
      have hit : i.val + t < n := by omega
      rw [pow_apply_eq_iterate, test_product p L hL P t i.val _
        (fun r hr => ih r (hr.trans hit)), ih _ hit, mul_zero]

theorem relation_of_left_kernel (p : ℕ) (P : MvPolynomial Bool k)
    (a : Fin (zDegree P + 1) → Polynomial k)
    (ha : Matrix.vecMul a (jetMatrix P p (zDegree P)) = 0) :
    ∑ i, φ (a i) * (deriv k p)^[i.val] P = 0 := by
  let M := jetMatrix P p (zDegree P)
  have hrow (i : Fin (zDegree P + 1)) : (deriv k p)^[i.val] P =
      ∑ j : Fin (zDegree P + 1), φ (M i j) * X true ^ j.val :=
    column_expansion (zDegree_iterate p P i.val)
  simp_rw [hrow, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hv : ∑ i, a i * M i j = 0 := congrFun ha j
  rw [← Finset.sum_mul, ← map_sum, hv, map_zero, zero_mul]

/-- The test associated to a column vector is a k[X]-linear combination
of the Z-coefficients. -/
private def test (b : Fin (d+1) → Polynomial k) : MvPolynomial Bool k →+ Polynomial k where
  toFun Q := ∑ j, column Q j.val * b j
  map_zero' := by simp
  map_add' Q R := by simp only [column_add, add_mul, Finset.sum_add_distrib]

private lemma test_coeff (b : Fin (d+1) → Polynomial k) (a : Polynomial k)
    (Q : MvPolynomial Bool k) : test b (φ a * Q) = a * test b Q := by
  change ∑ j, column (φ a * Q) j.val * b j = a * ∑ j, column Q j.val * b j
  simp only [column_mul_Xpoly, Finset.mul_sum, mul_assoc]

/-- The left and right kernels of a singular square matrix over k[X]
produce a single nonzero column vector annihilating all iterates. -/
theorem all_rows_of_singular (p : ℕ) (P : MvPolynomial Bool k)
    (h : (jetMatrix P p (zDegree P)).det = 0) :
    ∃ b : Fin (zDegree P + 1) → Polynomial k, b ≠ 0 ∧
      ∀ n : ℕ, ∑ j, column ((deriv k p)^[n] P) j.val * b j = 0 := by
  obtain ⟨a, ha, hleft⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  obtain ⟨b, hb, hright⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨b, hb, propagate P p (test b) (test_coeff b) a ha
    (relation_of_left_kernel p P a hleft) ?_⟩
  exact fun i => congrFun hright i

/-- In characteristic p, if 0 ≤ d = deg_Z P < p, the first d+1
derivatives form an invertible matrix over the fraction field of k[X]. -/
theorem jetMatrix_ne {p : ℕ} [CharP k p] (hp : p.Prime)
    {P : MvPolynomial Bool k} (hP : P ≠ 0) (hlt : zDegree P < p) :
    (jetMatrix P p (zDegree P)).det ≠ 0 := by
  intro hs
  obtain ⟨b, hb, hall⟩ := all_rows_of_singular p P hs
  exact hb (triangularity hp hP hlt b hall)

end
end Schinzel.Witt
