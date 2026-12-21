module

public import Schinzel.WittDet

@[expose] public section

/-!
# Independence of the columns against all higher derivatives
-/

namespace Schinzel.Witt

noncomputable section
open MvPolynomial
open Schinzel.Auxiliary

variable {k : Type*} [Field k] {P : MvPolynomial Bool k}

def pair (i j : ℕ) : Bool →₀ ℕ := Finsupp.single false i + Finsupp.single true j

@[simp] lemma pair_false (i j : ℕ) : pair i j false = i := by simp [pair]
@[simp] lemma pair_true (i j : ℕ) : pair i j true = j := by simp [pair]

lemma column_coeff (P : MvPolynomial Bool k) (i j : ℕ) :
    (column P j).coeff i = P.coeff (pair i j) := by
  rw [column, Polynomial.finsetSum_coeff, Finset.sum_eq_single (pair i j)]
  · simp
  · intro e _ hne
    by_cases h : e true = j
    · have hh : i ≠ e false := by
        intro hi
        apply hne
        ext b
        cases b <;> simp [h,hi]
      simp only [h, ite_true, Polynomial.coeff_monomial_of_ne _ hh]
    · simp [h]
  · intro hn
    simp [notMem_support_iff.mp hn]

@[simp] theorem column_zero (k : Type*) [Field k] (j : ℕ) :
    column (0 : MvPolynomial Bool k) j = 0 := by
  simp [column]

theorem column_add (P Q : MvPolynomial Bool k) (j : ℕ) :
    column (P + Q) j = column P j + column Q j := by
  ext i
  simp [column_coeff]

theorem column_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial Bool k) (j : ℕ) :
    column (∑ i ∈ s, f i) j = ∑ i ∈ s, column (f i) j := by
  ext i
  simp only [column_coeff, Polynomial.finsetSum_coeff, coeff_sum]

theorem column_X_mul (P : MvPolynomial Bool k) (j : ℕ) :
    column (X false * P) j = Polynomial.X * column P j := by
  ext i
  cases i with
  | zero =>
    rw [column_coeff, coeff_X_mul', Polynomial.coeff_X_mul_zero]
    simp
  | succ i =>
    have heq : pair (i+1) j = Finsupp.single false 1 + pair i j := by
      ext b
      cases b <;> simp [Nat.add_comm]
    rw [column_coeff, heq, coeff_X_mul, Polynomial.coeff_X_mul, column_coeff]

theorem column_mul_Xpoly (a : Polynomial k) (P : MvPolynomial Bool k) (j : ℕ) :
    column (Polynomial.aeval (X false) a * P) j = a * column P j := by
  induction a using Polynomial.induction_on with
  | C c =>
    ext i
    rw [Polynomial.aeval_C, algebraMap_eq, column_coeff, coeff_C_mul,
      Polynomial.coeff_C_mul, column_coeff]
  | add a b ha hb =>
    rw [map_add, add_mul, column_add, ha, hb, add_mul]
  | monomial n c ih =>
    rw [pow_succ', mul_left_comm, map_mul, Polynomial.aeval_X, mul_assoc,
      column_X_mul, ih]
    ring


theorem column_top (hP : P ≠ 0) : column P (zDegree P) ≠ 0 := by
  obtain ⟨e, he, hed⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hP)
    (fun e => e true)
  intro h
  apply mem_support_iff.mp he
  have hb : pair (e false) (e true) = e := by ext b; cases b <;> simp
  have hh := column_coeff P (e false) (zDegree P)
  rw [h, Polynomial.coeff_zero, zDegree, hed, hb] at hh
  exact hh.symm

theorem column_above {j : ℕ} (hj : zDegree P < j) : column P j = 0 := by
  ext i
  rw [column_coeff, Polynomial.coeff_zero]
  apply notMem_support_iff.mp
  intro he
  have h := z_le P he
  rw [pair_true] at h
  exact hj.not_ge h

theorem column_pderiv (P : MvPolynomial Bool k) (j : ℕ) :
    column (pderiv true P) j = Polynomial.C ((j+1 : ℕ) : k) * column P (j+1) := by
  ext i
  have hh : pair i j + Finsupp.single true 1 = pair i (j+1) := by
    ext b
    cases b <;> simp
  rw [column_coeff, coeff_pderiv, hh, pair_true, Polynomial.coeff_C_mul, column_coeff,
    Nat.cast_add_one, mul_comm]

/-- The initial polynomial and its iterates with orders divisible by p
give a triangular family in Z. This only requires p > deg_Z P. -/
theorem triangular_rows {p : ℕ} [CharP k p] (hp : p.Prime)
    (hP : P ≠ 0) (hlt : zDegree P < p) {j : ℕ} (hj : j ≤ zDegree P) :
    ∃ n : ℕ, column ((deriv k p)^[n] P) j ≠ 0 ∧
      ∀ t > j, column ((deriv k p)^[n] P) t = 0 := by
  induction hj using Nat.decreasingInduction with
  | self => exact ⟨0, column_top hP, fun _ ht => column_above ht⟩
  | of_succ j hj ih =>
    obtain ⟨n, htop, hz⟩ := ih
    refine ⟨p + n, ?_⟩
    rw [Function.iterate_add_apply, iter_char_eq hp]
    constructor
    · have hc : ((j+1 : ℕ) : k) ≠ 0 :=
        (CharP.cast_eq_zero_iff k p _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      rw [column_pderiv]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) htop
    · intro t ht
      rw [column_pderiv, hz (t+1) (by omega), mul_zero]


/-- The coefficient vectors of all iterates have zero right kernel.
The induction starts with the row supported in degree zero. -/
theorem triangularity {p : ℕ} [CharP k p] (hp : p.Prime)
    {P : MvPolynomial Bool k} (hP : P ≠ 0) (hlt : zDegree P < p)
    (b : Fin (zDegree P + 1) → Polynomial k)
    (hb : ∀ n : ℕ, ∑ j, column ((deriv k p)^[n] P) j.val * b j = 0) : b = 0 := by
  have aux (i : Fin (zDegree P + 1)) : b i = 0 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      obtain ⟨n, hn, hup⟩ := triangular_rows hp hP hlt (Nat.le_of_lt_succ i.isLt)
      have hm := hb n
      rw [Fintype.sum_eq_single i] at hm
      · exact (mul_eq_zero.mp hm).resolve_left hn
      · intro j hj
        rcases lt_or_gt_of_ne hj with h|h
        · rw [ih j h, mul_zero]
        · rw [hup j.val h, zero_mul]
  exact funext aux

end

end Schinzel.Witt

