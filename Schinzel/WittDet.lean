module

public import Schinzel.WittBridge
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-!
# Reducing the bounded elimination step to a determinant

An alternative to forming a Sylvester matrix is to take the coefficients
in Z of the initial derivatives of P. If this square matrix is nonsingular
the adjugate yields the required identity with cofactors of X-degree at
most B²p. This file makes the determinant hypothesis explicit.
-/

namespace Schinzel.Witt

noncomputable section

open MvPolynomial
open Schinzel.Auxiliary
open scoped Pointwise

variable {k : Type*} [Field k] {B p d : ℕ} {P : MvPolynomial Bool k}

/-- The coefficient of Z^j, viewed as a polynomial in X. -/
def column (P : MvPolynomial Bool k) (j : ℕ) : Polynomial k :=
  ∑ e ∈ P.support, if e true = j then Polynomial.monomial (e false) (P.coeff e) else 0

def zDegree (P : MvPolynomial Bool k) : ℕ := P.support.sup fun e => e true

theorem z_le (P : MvPolynomial Bool k) {e : Bool →₀ ℕ} (he : e ∈ P.support) :
    e true ≤ zDegree P :=
  Finset.le_sup (f := fun e : Bool →₀ ℕ => e true) he

theorem zDegree_le (hp : 0 < p) (h : Bounded (coordWeight p) (B * p) P) :
    zDegree P ≤ B := by
  apply Finset.sup_le
  intro e he
  have hh := h e he
  rw [weight_pair, Nat.mul_comm B p] at hh
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans hh) hp

theorem zDegree_deriv (p : ℕ) (P : MvPolynomial Bool k) :
    zDegree (deriv k p P) ≤ zDegree P := by
  apply Finset.sup_le
  intro e he
  have hmem {i : Bool} {m : Bool →₀ ℕ} (h : m ∈ (pderiv i P).support) :
      m + Finsupp.single i 1 ∈ P.support := by
    rw [mem_support_iff, coeff_pderiv] at h
    exact mem_support_iff.mpr (left_ne_zero_of_mul h)
  rw [deriv_apply] at he
  rcases Finset.mem_union.mp (MvPolynomial.support_sub Bool _ _ he) with h | h
  · simpa using z_le P (hmem h)
  · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
    rw [support_X_pow, Finset.mem_singleton] at hu
    subst u
    simpa using (Nat.le_add_right _ _).trans (z_le P (hmem hv))

theorem zDegree_iterate (p : ℕ) (P : MvPolynomial Bool k) (a : ℕ) :
    zDegree ((deriv k p)^[a] P) ≤ zDegree P := by
  induction a with
  | zero => exact le_rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact (zDegree_deriv _ _).trans ih

theorem column_degree {N : ℕ} (h : Bounded (coordWeight p) N P) (j : ℕ) :
    (column P j).natDegree ≤ N := by
  unfold column
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  split
  · apply (Polynomial.natDegree_monomial_le _).trans
    have hw := h e he
    rw [weight_pair] at hw
    exact (Nat.le_add_right _ _).trans hw
  · simp

theorem column_expansion (hd : zDegree P ≤ d) :
    P = ∑ j : Fin (d+1), Polynomial.aeval (X false) (column P j.val) * X true ^ j.val := by
  simp only [column, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  let z : Fin (d + 1) := ⟨e true, Nat.lt_succ_of_le ((z_le P he).trans hd)⟩
  rw [Fintype.sum_eq_single z]
  · simp only [z, ite_true, Polynomial.aeval_monomial, algebraMap_eq]
    rw [C_apply, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      monomial_mul_monomial, zero_add, mul_one, mul_one]
    have heq : e = Finsupp.single false (e false) + Finsupp.single true (e true) := by
      ext b
      cases b <;> simp
    exact congrArg (fun f => monomial f (P.coeff e)) heq
  · intro j hj
    have hne : e true ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [hne]


/-- Coefficient matrix of the first d+1 derivatives, including order zero. -/
def jetMatrix (P : MvPolynomial Bool k) (p d : ℕ) :
    Matrix (Fin (d+1)) (Fin (d+1)) (Polynomial k) :=
  Matrix.of fun i j => column ((deriv k p)^[i.val] P) j.val

theorem jetMatrix_degree (hp : 0 < p) (hP : Bounded (coordWeight p) (B * p) P)
    (i j : Fin (d+1)) : (jetMatrix P p d i j).natDegree ≤ B * p := by
  apply column_degree (p := p) (P := (deriv k p)^[i.val] P)
  intro e he
  obtain ⟨f, hf, hw⟩ := iterate_support hp P _ e he
  have h := hP f hf
  rw [weight_pair, hw] at h
  rw [weight_pair]
  exact (Nat.le_add_right _ _).trans h

theorem det_bound {n N : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial k))
    (hM : ∀ i j, (M i j).natDegree ≤ N) : M.det.natDegree ≤ n * N := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro g _
  have hprod : (∏ i, M (g i) i).natDegree ≤ n * N := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ N fun i _ => hM (g i) i).trans (by simp)
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h|h
  · rwa [h, one_smul]
  · rwa [h, Units.neg_smul, one_smul, Polynomial.natDegree_neg]

theorem adjugate_bound {N : ℕ} (M : Matrix (Fin (d+1)) (Fin (d+1)) (Polynomial k))
    (hM : ∀ i j, (M i j).natDegree ≤ N) (i j : Fin (d+1)) :
    (M.adjugate i j).natDegree ≤ d * N := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  refine Polynomial.natDegree_mul_le.trans ?_
  have hh : ((-1 : Polynomial k) ^ (j.val + i.val)).natDegree = 0 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_neg, Polynomial.natDegree_one, mul_zero]
  rw [hh, zero_add]
  exact det_bound _ (fun r s => hM (j.succAbove r) (i.succAbove s))

theorem embed_bound {L : Polynomial k} {N : ℕ} (h : L.natDegree ≤ N) :
    Bounded (coordWeight p) N (Polynomial.aeval (X false : MvPolynomial Bool k) L) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  apply Bounded.sum
  intro i hi
  have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans h
  refine Bounded.mono ((Bounded.const (coordWeight p) (L.coeff i)).mul
    ((Bounded.var (coordWeight p) false).pow i)) ?_
  simpa [coordWeight] using hi'


/-- The adjugate identity acting on the powers of Z. -/
theorem determinant_identity (hd : zDegree P ≤ d) (p : ℕ) :
    Polynomial.aeval (X false) (jetMatrix P p d).det =
      ∑ i : Fin (d+1), Polynomial.aeval (X false) ((jetMatrix P p d).adjugate 0 i) *
        (deriv k p)^[i.val] P := by
  let M := jetMatrix P p d
  let φ : Polynomial k →ₐ[k] MvPolynomial Bool k := Polynomial.aeval (X false : MvPolynomial Bool k)
  have hrow (i : Fin (d+1)) : (deriv k p)^[i.val] P =
      ∑ j : Fin (d+1), φ (M i j) * (X true : MvPolynomial Bool k) ^ j.val :=
    column_expansion ((zDegree_iterate p P i.val).trans hd)
  change φ M.det = ∑ i, φ (M.adjugate 0 i) * (deriv k p)^[i.val] P
  simp_rw [hrow, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  have hcol (j : Fin (d+1)) :
      (∑ i, φ (M.adjugate 0 i * M i j) * X true ^ j.val) =
        φ (M.det * (1 : Matrix (Fin (d+1)) (Fin (d+1)) (Polynomial k)) 0 j) * X true ^ j.val := by
    rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, Matrix.adjugate_mul]
    rfl
  simp_rw [hcol]
  rw [Fintype.sum_eq_single 0]
  · simp
  · intro j hj
    simp [Matrix.one_apply_ne (Ne.symm hj)]

/-- Nonvanishing of one consecutive derivative determinant suffices.
In fact the cofactor weight here is at most B²p. -/
theorem eliminates_of_det_ne_zero (hp : 0 < p) (hP : Bounded (coordWeight p) (B * p) P)
    (hne : (jetMatrix P p (zDegree P)).det ≠ 0) : Eliminates B p P := by
  let n := zDegree P
  let M := jetMatrix P p n
  let A (i : Fin (n+1)) := Polynomial.aeval (X false : MvPolynomial Bool k) (M.adjugate 0 i)
  let extA (i : Fin (B+1)) := if h : i.val < n+1 then A ⟨i.val, h⟩ else 0
  have hd : n ≤ B := zDegree_le hp hP
  refine ⟨M.det, extA, hne, ?_, ?_⟩
  · intro i
    unfold extA
    split
    · apply embed_bound
      refine (adjugate_bound M (jetMatrix_degree hp hP) _ _).trans ?_
      exact (Nat.mul_le_mul_right _ hd).trans (by nlinarith [Nat.zero_le (B ^ 2 * p)])
    · intro e he
      simp at he
  · refine (determinant_identity (P := P) (d := n) le_rfl p).trans ?_
    let e : Fin (n+1) → Fin (B+1) := Fin.castLE (Nat.succ_le_succ hd)
    apply Fintype.sum_of_injective e (Fin.castLE_injective _)
    · intro j hj
      have h : ¬ j.val < n + 1 := fun h => hj ⟨⟨j.val, h⟩, rfl⟩
      simp only [extA, dite_eq_right h, zero_mul]
    · intro i
      change A i * _ = (if h : i.val < n+1 then A ⟨i.val,h⟩ else 0) * _
      rw [dite_eq_left i.isLt]
      rfl


end

end Schinzel.Witt
