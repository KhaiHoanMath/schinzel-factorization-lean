module

public import Schinzel.CoverPolynomial
public import Schinzel.UpperTruncation
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Independence before evaluation on a cyclic cover

In a proposed relation choose the largest outer degree qλ+b occurring
with a nonzero scalar. The residue b and the truncation index λ are
then fixed. After cancellation of the common leading coefficient the
remaining terms are distinct monomials in the first coordinate.
-/

namespace Schinzel
open Polynomial

variable {K : Type*} [Field K] {n q h : ℕ} {G : Polynomial (K[X])}

/-- A truncated row multiplied by powers of the two coordinates on the cover. -/
noncomputable def cyclicRow (a : ℕ) (G : Polynomial (K[X])) (i : Fin n × Fin q × Fin h) :=
  coverRow a q i.2.2.val i.2.1.val (upperCut G (G.natDegree - i.1.val))

theorem cyclicRow_natDegree (a : ℕ) (hg : G ≠ 0) (hn : n ≤ G.natDegree) (hq : 0 < q)
    (i : Fin n × Fin q × Fin h) :
    (cyclicRow a G i).natDegree = q * i.1.val + i.2.1.val := by
  rw [cyclicRow, coverRow_natDegree a hq _ _ (upperCut_ne_zero hg (Nat.sub_le ..)),
    upperCut_natDegree, Nat.sub_sub_self (i.1.isLt.le.trans hn)]

/-- The same bound holds after taking any linear combination of the rows. -/
theorem cyclicRow_degree_lt (a : ℕ) (hg : G ≠ 0) (hn : n ≤ G.natDegree) (hq : 0 < q)
    (hn' : 0 < n) (c : Fin n × Fin q × Fin h → K) :
    (∑ i, C (C (c i)) * cyclicRow a G i).natDegree < n * q := by
  have hp := Nat.mul_pos hn' hq
  suffices hh : (∑ i, C (C (c i)) * cyclicRow a G i).natDegree ≤ n * q - 1 by omega
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le ..).trans
  rw [cyclicRow_natDegree a hg hn hq]
  have hb : q * i.1.val + i.2.1.val < n * q := by
    rw [Nat.mul_comm n]
    exact (Nat.add_lt_add_left i.2.1.isLt _).trans_le
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left q i.1.isLt)
  omega

private theorem cyclic_pair_eq (hq : 0 < q) {i j : Fin n × Fin q × Fin h}
    (he : q * i.1.val + i.2.1.val = q * j.1.val + j.2.1.val) :
    i.1 = j.1 ∧ i.2.1 = j.2.1 := by
  have hb := congrArg (fun x => x % q) he
  simp only [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_eq_of_lt i.2.1.isLt,
    Nat.mod_eq_of_lt j.2.1.isLt] at hb
  rw [hb] at he
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel he)), Fin.ext hb⟩

/-- No nontrivial relation exists over the field of constants. -/
theorem cyclicRow_independent (a : ℕ) (hg : G ≠ 0) (hn : n ≤ G.natDegree) (hq : 0 < q)
    (c : Fin n × Fin q × Fin h → K) (hc : ∃ i, c i ≠ 0) :
    (∑ i, C (C (c i)) * cyclicRow a G i) ≠ 0 := by
  classical
  let D (i : Fin n × Fin q × Fin h) := q * i.1.val + i.2.1.val
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hc
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s D hs
  let A := (coverPoly a q (upperCut G (G.natDegree - j.1.val))).leadingCoeff
  have hA : A ≠ 0 :=
    leadingCoeff_ne_zero.mpr (coverPoly_ne_zero a hq (upperCut_ne_zero hg (Nat.sub_le ..)))
  let f (i : Fin n × Fin q × Fin h) : K[X] :=
    if D i = D j then C (c i) * X ^ i.2.2.val else 0
  have hcoeff (i : Fin n × Fin q × Fin h) :
      (C (C (c i)) * cyclicRow a G i).coeff (D j) = f i * A := by
    rw [coeff_C_mul]
    by_cases he : D i = D j
    · have hidx := (cyclic_pair_eq (i := i) (j := j) hq he).1
      have hd : (cyclicRow a G i).natDegree = D j := (cyclicRow_natDegree a hg hn hq i).trans he
      rw [← hd, coeff_natDegree, cyclicRow, coverRow, leadingCoeff_mul, leadingCoeff_C_mul_X_pow,
        hidx, show f i = C (c i) * X ^ i.2.2.val from ite_eq_left he, mul_assoc]
    rw [show f i = 0 from ite_eq_right he, zero_mul]
    by_cases hi : c i = 0
    · rw [hi, map_zero, zero_mul]
    have hlt := lt_of_le_of_ne (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) he
    rw [coeff_eq_zero_of_natDegree_lt ((cyclicRow_natDegree a hg hn hq i).trans_lt hlt), mul_zero]
  have hlead : (∑ i, f i).coeff j.2.2.val = c j := by
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · simp [f]
    · intro i _ hij
      by_cases he : D i = D j
      · obtain ⟨h₁, h₂⟩ := cyclic_pair_eq (i := i) (j := j) hq he
        have h₃ : j.2.2.val ≠ i.2.2.val :=
          fun e => hij (Prod.ext h₁ (Prod.ext h₂ (Fin.ext e.symm)))
        rw [show f i = C (c i) * X ^ i.2.2.val from ite_eq_left he,
          coeff_C_mul_X_pow, ite_eq_right h₃]
      · rw [show f i = 0 from ite_eq_right he, coeff_zero]
    · simp
  intro hz
  have hh := congrArg (fun P : Polynomial (K[X]) => P.coeff (D j)) hz
  simp only [finsetSum_coeff, hcoeff, ← Finset.sum_mul, coeff_zero] at hh
  rw [(mul_eq_zero.mp hh).resolve_right hA, coeff_zero] at hlead
  exact (Finset.mem_filter.mp hj).2 hlead.symm

end Schinzel
