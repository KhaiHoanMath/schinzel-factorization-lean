module

public import Schinzel.IntermediateDual

@[expose] public section

/-!
# Balanced dual columns of the relation lattice

Choose a coordinate of maximal absolute value. Reducing all dual
columns modulo the first column at this coordinate keeps each pivot
in the central half interval. The complementary-minor estimate then
controls the transverse component uniformly, with an inverse gain
in the length of the corresponding relation. These are integral
estimates, so that no metric normalization is needed.
-/

namespace Schinzel
open Matrix Intermediate
open scoped Matrix

variable {n D : ℕ} {B C : Mat (n+1)} {u : Vec (n+1)}

theorem relation_product_lower (h : B*C = 1) (hu : C.col 0 = u) :
    radius u ≤ n.factorial * ∏ j : Fin n, radius (B j.succ) := by
  have ht : Cᵀ*Bᵀ = 1 := by rw [← transpose_mul,h,transpose_one]
  rw [← hu]
  apply Finset.sup_le
  intro i _
  change (Cᵀ 0 i).natAbs ≤ _
  rw [← unimodular_minor ht i,← det_transpose]
  apply det_rows
  intro j k
  exact inBox_radius (B j.succ) (i.succAbove k)

theorem exists_long_relation (h : B*C = 1) (hu : C.col 0 = u)
    (hd : n.factorial * D^n < radius u) :
    ∃ i : Fin n, D < radius (B i.succ) := by
  by_contra! hsmall
  have hb : (∏ j : Fin n, radius (B j.succ)) ≤ ∏ _ : Fin n, D :=
    Finset.prod_le_prod fun i _ => hsmall i
  simp at hb
  exact hd.not_ge ((relation_product_lower h hu).trans (Nat.mul_le_mul_left _ hb))

namespace Intermediate

lemma shear_inverse (t : Vec n) : shear (-t) 1 * shear t 1 = 1 := by
  ext i j
  cases j using Fin.cases with
  | zero =>
    change ((shear (-t) 1 * shear t 1).col 0) i = _
    rw [shear_first]
    cases i using Fin.cases <;> simp [shear,block]
  | succ j =>
    rw [shear_rest,Matrix.mul_one]
    cases i using Fin.cases <;> simp [shear,block,rest,Matrix.one_apply,(Fin.succ_ne_zero j).symm]

lemma shear_tail (t : Vec n) (B : Mat (n+1)) (i : Fin n) :
    (shear t 1 * B) i.succ = B i.succ := by
  funext j
  simp [Matrix.mul_apply,shear,block,Fin.sum_univ_succ,Matrix.one_apply]

lemma row_length_pos (h : B*C = 1) (i : Fin (n+1)) : 0 < radius (B i) := by
  have ht : Cᵀ*Bᵀ = 1 := by rw [← transpose_mul,h,transpose_one]
  exact radius_pos_of_ne_zero (col_ne_zero (split_injective ht) i)

lemma balance_pivot (h : B*C = 1) (hu : C.col 0 = u) :
    ∃ (B' C' : Mat (n+1)) (k : Fin (n+1)),
      B'*C' = 1 ∧ C'.col 0 = u ∧ (∀ i : Fin n, B' i.succ = B i.succ) ∧
      (u k).natAbs = radius u ∧ (∀ i : Fin n, 2*(C' k i.succ).natAbs ≤ radius u) := by
  obtain ⟨k,hk,hk'⟩ := pivot (col_ne_zero (split_injective h) 0)
  change C k 0 ≠ 0 at hk
  choose t ht using fun i : Fin n => nearest_multiple hk (C k i.succ)
  refine ⟨shear (-t) 1 * B,C * shear t 1,k,?_,(shear_first C t 1).trans hu,
    shear_tail _ _,hu ▸ hk',?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc B,h,Matrix.one_mul,shear_inverse]
  · intro i
    rw [shear_rest,Matrix.mul_one,← hu,← hk']
    exact ht i

lemma transverse_bound (h : B*C = 1) (hu : C.col 0 = u)
    (hb : (∏ j : Fin n, radius (B j.succ)) ≤ 2^(n*(n-1)/2) * radius u)
    (i : Fin n) (k j : Fin (n+1)) :
    (u k*C j i.succ-u j*C k i.succ).natAbs * radius (B i.succ) ≤
      (n+1).factorial * 2^(n*(n-1)/2) * radius u := by
  rw [← hu,mul_assoc]
  exact (complement_bound h i k j).trans (Nat.mul_le_mul_left _ (by rwa [hu]))

lemma balanced_length (h : B*C = 1) (hu : C.col 0 = u)
    (hb : (∏ j : Fin n, radius (B j.succ)) ≤ 2^(n*(n-1)/2) * radius u)
    {k : Fin (n+1)} (hk : (u k).natAbs = radius u)
    (i : Fin n) (hi : 2*(C k i.succ).natAbs ≤ radius u) :
    radius (C.col i.succ) ≤ (n+1).factorial * 2^(n*(n-1)/2) + radius u := by
  have hp : 0 < radius u := by
    rw [← hu]
    exact radius_pos_of_ne_zero (col_ne_zero (split_injective h) _)
  apply Finset.sup_le
  intro j _
  have ht := (Nat.le_mul_of_pos_right _ (row_length_pos h i.succ)).trans
    (transverse_bound h hu hb i k j)
  have he := Int.natAbs_add_le (u k*C j i.succ-u j*C k i.succ) (u j*C k i.succ)
  rw [sub_add_cancel,Int.natAbs_mul,hk,mul_comm,Int.natAbs_mul] at he
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [add_mul]
  exact he.trans (Nat.add_le_add ht (Nat.mul_le_mul (inBox_radius u _) (by omega)))

end Intermediate

theorem balanced_relations (hu : coordGcd u = 1) :
    ∃ (B C : Mat (n+1)) (k : Fin (n+1)), B*C = 1 ∧ C.col 0 = u ∧
      (∏ j : Fin n, radius (B j.succ)) ≤ 2^(n*(n-1)/2) * radius u ∧
      (u k).natAbs = radius u ∧
      (∀ i : Fin n, 2*(C k i.succ).natAbs ≤ radius u) ∧
      (∀ i : Fin n, radius (C.col i.succ) ≤ (n+1).factorial * 2^(n*(n-1)/2) + radius u) := by
  obtain ⟨B,C,h,hc,hb⟩ := reduced_relations hu
  obtain ⟨B',C',k,h',hc',hr,hk,hi⟩ := balance_pivot h hc
  have hb' : (∏ j : Fin n, radius (B' j.succ)) ≤ 2^(n*(n-1)/2) * radius u := by
    simpa only [hr] using hb
  exact ⟨B',C',k,h',hc',hb',hk,hi,fun i => balanced_length h' hc' hb' hk i (hi i)⟩

end Schinzel
