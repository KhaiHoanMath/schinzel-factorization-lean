module

public import Schinzel.IntermediateShortest

@[expose] public section

/-!
# Scaled integral projection and its maximal minors

Let `P` have first column `v` and remaining columns `W`. For a pivot
coordinate `k` set `d = v k`. The projection has columns
`d Wⱼ − Wₖⱼ v`. A single triangular transformation computes the
relation between all maximal minors, with no division by `d`.
-/

namespace Schinzel.Intermediate
open Matrix
open scoped Matrix

variable {n r : ℕ}

def rest (P : Rect n (r+1)) : Rect n r := P.submatrix id Fin.succ

def shear (t : Vec r) (Q : Mat r) := block 1 t 0 Q

theorem shear_det (t : Vec r) (Q : Mat r) : (shear t Q).det = Q.det := by
  have h : (shear t Q).submatrix Fin.succ Fin.succ = Q := by
    ext i j
    simp [shear,block]
  rw [det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero,h]
  simp [shear,block]

theorem shear_unit (t : Vec r) {Q : Mat r} (hq : IsUnit Q) : IsUnit (shear t Q) := by
  rwa [Matrix.isUnit_iff_isUnit_det,shear_det,← Matrix.isUnit_iff_isUnit_det]

variable (P : Rect n (r+1)) (k : Fin n)

lemma shear_first (t : Vec r) (Q : Mat r) :
    (P * shear t Q).col 0 = P.col 0 := by
  funext i
  simp [Matrix.mul_apply, Fin.sum_univ_succ, shear, block]

lemma shear_rest (t : Vec r) (Q : Mat r) (i : Fin n) (j : Fin r) :
    (P * shear t Q) i j.succ = P i 0 * t j + (rest P * Q) i j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, shear, block, rest]

def project : Rect n r :=
  Matrix.of fun i j => P k 0 * P i j.succ - P i 0 * P k j.succ

lemma project_apply (x : Vec r) (i : Fin n) :
    (project P k *ᵥ x) i =
      P k 0 * (rest P *ᵥ x) i - P i 0 * (rest P *ᵥ x) k := by
  simp only [project,mulVec,Matrix.of_apply,dotProduct,rest,submatrix_apply,id_eq,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma project_injective (hi : Function.Injective P.mulVec) (hd : P k 0 ≠ 0) :
    Function.Injective (project P k).mulVec := by
  change Function.Injective (project P k).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  let y : Vec (r+1) := Fin.cons (-((rest P *ᵥ x) k)) (P k 0 • x)
  have hy : P *ᵥ y = project P k *ᵥ x := by
    funext i
    rw [project_apply,mulVec,dot_cons]
    have ht : tail y = P k 0 • x := by funext j; simp [y]
    rw [ht,dotProduct_smul,smul_eq_mul]
    change P i 0 * (-((rest P *ᵥ x) k)) + P k 0 * (rest P *ᵥ x) i = _
    ring
  have hz := hi ((hy.trans hx).trans (P.mulVec_zero).symm)
  funext j
  have h' := congrFun hz j.succ
  simpa [y,hd] using h'

lemma project_minor (f : Fin r → Fin n) :
    P k 0 * (project P k |>.submatrix f id).det =
      (P.submatrix (Fin.cons k f) id).det * P k 0 ^ r := by
  let t : Vec r := fun j => - P k j.succ
  let Q : Mat r := P k 0 • 1
  let Z := (P * shear t Q).submatrix (Fin.cons k f) id
  have hr (i : Fin n) (j : Fin r) :
      (P * shear t Q) i j.succ = project P k i j := by
    rw [shear_rest,show Q = P k 0 • (1 : Mat r) from rfl,Matrix.mul_smul,Matrix.mul_one]
    simp [project,rest,t]
    ring
  have hZ : Z.submatrix Fin.succ Fin.succ = (project P k).submatrix f id := by
    ext i j
    simp [Z,hr]
  have hz₁ : Z 0 0 = P k 0 := congrFun (shear_first P t Q) k
  have hz₂ (j : Fin r) : Z 0 j.succ = 0 := by
    change (P * shear t Q) k j.succ = _
    rw [hr]
    simp [project]
  have hdet : Z.det = P k 0 * ((project P k).submatrix f id).det := by
    rw [det_succ_row_zero,Fin.sum_univ_succ,Fin.succAbove_zero,hZ,hz₁]
    simp [hz₂]
  rw [← hdet]
  unfold Z
  rw [Matrix.submatrix_mul P _ _ id id Function.bijective_id]
  have hq : Q.det = P k 0 ^ r := by
    unfold Q
    rw [det_smul,det_one,mul_one,Fintype.card_fin]
  simp [det_mul,shear_det,hq]

end Schinzel.Intermediate
