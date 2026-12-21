module

public import Schinzel.IntermediateGraphWord

@[expose] public section

/-!
# Controlling one coordinate of a bivariate resultant

In the Sylvester determinant each of the first m columns contributes
a coefficient of the second polynomial. The remaining n columns
contribute coefficients of the first. We keep both bounds separately,
since the coordinate of the auxiliary polynomial can be much larger.
-/

namespace Schinzel.Toric
open Polynomial

variable {K : Type*} [Field K] {D M m n : ℕ}

def YBound (D : ℕ) (P : Polynomial (K[X])) : Prop :=
  ∀ i, (P.coeff i).natDegree ≤ D

lemma YBound.zero (D : ℕ) : YBound (K := K) D 0 := by
  intro i
  simp

lemma YBound.mul {P G : Polynomial (K[X])} (hP : YBound D P) (hG : YBound M G) :
    YBound (D+M) (P*G) := by
  intro i
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  exact fun j _ => natDegree_mul_le.trans (Nat.add_le_add (hP j.1) (hG j.2))

lemma YBound.prod {ι : Type*} (S : Finset ι) (f : ι → Polynomial (K[X])) (d : ι → ℕ)
    (h : ∀ i ∈ S, YBound (d i) (f i)) : YBound (∑ i ∈ S, d i) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro i
    simp only [Finset.prod_empty,Finset.sum_empty,coeff_one]
    split <;> simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

lemma YBound.sum {ι : Type*} (S : Finset ι) (f : ι → Polynomial (K[X]))
    (h : ∀ i ∈ S, YBound D (f i)) : YBound D (∑ i ∈ S, f i) := by
  intro j
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi j

lemma YBound.det (A : Matrix (Fin n) (Fin n) (Polynomial (K[X]))) (d : Fin n → ℕ)
    (h : ∀ i j, YBound (d j) (A i j)) :
    YBound (∑ j, d j) A.det := by
  rw [Matrix.det_apply']
  apply YBound.sum
  intro σ _
  rw [← zsmul_eq_mul]
  have hh := YBound.prod Finset.univ (fun j => A (σ j) j) d (fun j _ => h _ _)
  intro i
  rw [← lcoeff_apply,map_zsmul,lcoeff_apply]
  exact (natDegree_smul_le _ _).trans (hh i)

lemma YBound.resultant {P G : Polynomial (Polynomial (K[X]))}
    (hP : ∀ i, YBound D (P.coeff i)) (hG : ∀ i, YBound M (G.coeff i)) :
    YBound (m*M+n*D) (P.resultant G m n) := by
  let d (j : Fin (m+n)) : ℕ := j.addCases (fun _ => M) (fun _ => D)
  have he : (∑ j, d j) = m*M+n*D := by simp [d,Fin.sum_univ_add]
  rw [← he]
  apply YBound.det
  intro i j
  induction j using Fin.addCases <;> simp only [sylvester,d,Matrix.of_apply,Fin.addCases_left,
    Fin.addCases_right] <;> split
  · exact hG _
  · exact YBound.zero _
  · exact hP _
  · exact YBound.zero _

end Schinzel.Toric
