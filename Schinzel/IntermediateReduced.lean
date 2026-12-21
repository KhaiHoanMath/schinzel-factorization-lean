module

public import Schinzel.IntermediateReducedLift

@[expose] public section

/-!
# A basis of bounded orthogonality defect in the sup norm

For rank `r` in arbitrary ambient dimension, the product of the new
column lengths is at most `2^{r(r−1)/2}` times one maximal minor of
the given matrix. This elementary existence proof has no algorithmic
complexity assertion.
-/

namespace Schinzel.Intermediate
open Matrix
open scoped Matrix

variable {n r : ℕ}

def defect : ℕ → ℕ
  | 0 => 1
  | r+1 => 2^r * defect r

theorem defect_eq (r : ℕ) : defect r = 2^(r*(r-1)/2) := by
  induction r with
  | zero => simp [defect]
  | succ r ih =>
    rw [defect,ih,← pow_add]
    congr 1
    cases r <;> simp [Nat.succ_mul,Nat.mul_succ]
    omega

lemma minor_unit (M : Rect n r) {B : Mat r} (h : IsUnit B) (f : Fin r → Fin n) :
    ((M*B).submatrix f id).det.natAbs = (M.submatrix f id).det.natAbs := by
  rw [Matrix.submatrix_mul M B f id id Function.bijective_id,Matrix.det_mul,Int.natAbs_mul]
  have hd := Int.natAbs_of_isUnit ((Matrix.isUnit_iff_isUnit_det B).mp h)
  simp [hd]

lemma projection_bound {P : Rect n (r+1)} {k : Fin n} {Q : Mat r}
    (h : Shortest P) (hk : (P k 0).natAbs = radius (P.col 0))
    (hd : P k 0 ≠ 0) (hq : IsUnit Q) {f : Fin r → Fin n}
    (hprod : lengths (project P k * Q) ≤ defect r * ((project P k).submatrix f id).det.natAbs) :
    ∃ t : Vec r, lengths (P * shear t Q) ≤
      defect (r+1) * (P.submatrix (Fin.cons k f) id).det.natAbs := by
  obtain ⟨t,ht⟩ := lift_product h hk hd hq
  have he := congrArg Int.natAbs (project_minor P k f)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow] at he
  refine ⟨t,Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := r) (Int.natAbs_pos.mpr hd))⟩
  refine ht.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod)).trans_eq ?_)
  rw [defect]
  calc
    _ = 2^r * defect r * ((P k 0).natAbs * ((project P k).submatrix f id).det.natAbs) := by ring
    _ = _ := by rw [he]; ring

/-- A unimodular change producing short columns. The minor is of
the input matrix, so any a priori minor bound can be used directly. -/
theorem reduced_basis (M : Rect n r) (hi : Function.Injective M.mulVec) :
    ∃ (B : Mat r) (f : Fin r → Fin n), IsUnit B ∧
      lengths (M*B) ≤ defect r * (M.submatrix f id).det.natAbs := by
  induction r with
  | zero =>
    refine ⟨1,Fin.elim0,isUnit_one,?_⟩
    simp [lengths,defect,Matrix.det_fin_zero]
  | succ r ih =>
    obtain ⟨B,hB,hshort⟩ := exists_shortest_first M
    have hi' := injective_unit hi hB
    obtain ⟨k,hk',hk⟩ := pivot (col_ne_zero hi' 0)
    obtain ⟨Q,f,hQ,hprod⟩ := ih _ (project_injective _ k hi' hk')
    obtain ⟨t,ht⟩ := projection_bound hshort hk hk' hQ hprod
    refine ⟨B * shear t Q,Fin.cons k f,hB.mul (shear_unit _ hQ),?_⟩
    rw [← Matrix.mul_assoc,← minor_unit M hB]
    exact ht

end Schinzel.Intermediate
