module

public import Schinzel.IntermediateOrtho

@[expose] public section

/-!
# Two complementary columns of a unimodular inverse

Replacing two rows by coordinate rows gives the required minor of the
inverse. The computation reduces to a determinant of order two by
Sylvester's identity. A rowwise Leibniz bound then charges only the
remaining rows.
-/

namespace Schinzel.Intermediate
open Matrix
open scoped Matrix

variable {n : ℕ}

lemma det_rows {A : Mat n} {R : Fin n → ℕ} (h : ∀ i, inBox (R i) (A i)) :
    A.det.natAbs ≤ n.factorial * ∏ i, R i := by
  rw [← det_transpose,Matrix.det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), ∏ i, R i := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Int.natAbs_mul,Int.cast_id,Int.units_natAbs,one_mul,Int.natAbs_prod]
      exact Finset.prod_le_prod fun i _ => h i (σ i)
    _ = _ := by simp [Fintype.card_perm]

lemma det_two_rows (i : Fin n) (a b : Vec (n+1)) :
    (((1 : Mat (n+1)).updateRow 0 a).updateRow i.succ b).det =
      a 0*b i.succ-a i.succ*b 0 := by
  let X : Rect (n+1) 2 := Matrix.of fun j =>
    ![if j = 0 then 1 else 0,if j = i.succ then 1 else 0]
  let Y : Rect 2 (n+1) := Matrix.of
    ![a - (1 : Mat (n+1)) 0,b - (1 : Mat (n+1)) i.succ]
  have hxy : ((1 : Mat (n+1)).updateRow 0 a).updateRow i.succ b = 1 + X*Y := by
    ext j k
    by_cases hj : j = 0
    · simp [hj,(Fin.succ_ne_zero i).symm,Matrix.updateRow_apply,X,Y,Matrix.mul_apply,Fin.sum_univ_two]
    by_cases hi : j = i.succ
    · simp [hi,Matrix.updateRow_apply,X,Y,Matrix.mul_apply,Fin.sum_univ_two]
    simp [hj,hi,Matrix.updateRow_apply,X,Y,Matrix.mul_apply,Fin.sum_univ_two]
  have h₀ (j : Fin 2) : (Y*X) j 0 = Y j 0 := by
    simp [Matrix.mul_apply,X]
  have h₁ (j : Fin 2) : (Y*X) j 1 = Y j i.succ := by
    simp [Matrix.mul_apply,X]
  rw [hxy,Matrix.det_one_add_mul_comm,Matrix.det_fin_two]
  simp only [Matrix.add_apply,h₀,h₁]
  simp [Y,(Fin.succ_ne_zero i).symm]

lemma det_complement {B C : Mat (n+1)} (h : B*C = 1) (i : Fin n) (p q : Fin (n+1)) :
    ((B.updateRow 0 (Pi.single p 1)).updateRow i.succ (Pi.single q 1)).det.natAbs =
      (C p 0*C q i.succ-C p i.succ*C q 0).natAbs := by
  let Z := (B.updateRow 0 (Pi.single p 1)).updateRow i.succ (Pi.single q 1)
  have hu : IsUnit C := ⟨⟨C,B,mul_eq_one_comm.mp h,h⟩,rfl⟩
  have hd := Int.natAbs_of_isUnit ((Matrix.isUnit_iff_isUnit_det C).mp hu)
  have he : Z.det.natAbs = (Z*C).det.natAbs := by
    rw [det_mul,Int.natAbs_mul,hd,mul_one]
  rw [he]
  unfold Z
  rw [updateRow_mul,updateRow_mul,h,single_one_vecMul,single_one_vecMul,det_two_rows]
  rfl

lemma product_omit (f : Fin n → ℕ) (i : Fin n) :
    (∏ j, if j = i then 1 else f j) * f i = ∏ j, f j := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),ite_eq_left rfl,mul_one]
  rw [← Finset.prod_erase_mul _ f (Finset.mem_univ i)]
  congr 1
  exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1

lemma complement_bound {B C : Mat (n+1)} (h : B*C = 1) (i : Fin n) (p q : Fin (n+1)) :
    (C p 0*C q i.succ-C q 0*C p i.succ).natAbs * radius (B i.succ) ≤
      (n+1).factorial * ∏ j : Fin n, radius (B j.succ) := by
  let Z := (B.updateRow 0 (Pi.single p 1)).updateRow i.succ (Pi.single q 1)
  let f := fun j : Fin n => radius (B j.succ)
  let R : Fin (n+1) → ℕ := Fin.cons 1 fun j => if j = i then 1 else f j
  have hr (j : Fin (n+1)) : inBox (R j) (Z j) := by
    intro k
    cases j using Fin.cases with
    | zero =>
      simp [Z,R,Matrix.updateRow_apply,Pi.single_apply,(Fin.succ_ne_zero i).symm]
      split <;> simp
    | succ j =>
      by_cases hji : j = i
      · simp [hji,Z,R,Matrix.updateRow_apply,Pi.single_apply]
        split <;> simp
      simpa [Z,R,Matrix.updateRow_apply,hji,f] using inBox_radius (B j.succ) k
  rw [mul_comm (C q 0),← det_complement h i p q]
  refine (Nat.mul_le_mul_right _ (det_rows (A := Z) hr)).trans_eq ?_
  rw [mul_assoc,Fin.prod_univ_succ]
  simpa [R,f] using congrArg ((n+1).factorial * ·) (product_omit f i)

end Schinzel.Intermediate
