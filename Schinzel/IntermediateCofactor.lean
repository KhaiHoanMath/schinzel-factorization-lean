module

public import Schinzel.IntermediateReduced

@[expose] public section

/-!
# Maximal minors of a primitive relation lattice

Complete the primitive row to a unimodular matrix. The complementary
columns of its inverse generate the relation lattice. The absolute
maximal minors of this lattice are precisely the absolute coordinates
of the primitive row, with zeros allowed for repeated row indices.
-/

namespace Schinzel.Intermediate
open Matrix
open scoped Matrix

variable {n : ℕ}

lemma unimodular_row {u : Vec (n+1)} (hu : coordGcd u = 1) :
    ∃ L M : Mat (n+1), L*M = 1 ∧ L 0 = u := by
  have hn : u ≠ 0 := by
    intro h
    have hz := coordGcd_smul 0 u
    rw [h] at hu
    simp [hu] at hz
  obtain ⟨B,d,hB,_,he⟩ := first_column hn
  have hd : IsUnit d := by
    apply Int.isUnit_iff_natAbs_eq.mpr
    apply Nat.eq_one_of_dvd_one
    rw [← hu]
    apply Finset.dvd_gcd
    intro i _
    rw [he,Pi.smul_apply,smul_eq_mul,Int.natAbs_mul]
    exact dvd_mul_right _ _
  have hl : IsUnit (d • B)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det,det_transpose,det_smul]
    exact (hd.pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  obtain ⟨M,hM⟩ := hl.exists_right_inv
  exact ⟨_,M,hM,he.symm⟩

lemma unimodular_minor {M L : Mat (n+1)} (h : L*M = 1) (j : Fin (n+1)) :
    ((rest M).submatrix j.succAbove id).det.natAbs = (L 0 j).natAbs := by
  have hua : IsUnit M := ⟨⟨M,L,mul_eq_one_comm.mp h,h⟩,rfl⟩
  have hdet := Int.natAbs_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).mp hua)
  have had : M.adjugate = M.det • L := by
    calc
      _ = M.adjugate * (M * L) := by rw [mul_eq_one_comm.mp h,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  have he := Matrix.adjugate_fin_succ_eq_det_submatrix M 0 j
  rw [had,Matrix.smul_apply,smul_eq_mul,Fin.succAbove_zero] at he
  have hv := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_mul,hdet,one_mul,Int.natAbs_pow] at hv
  simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul] at hv
  exact hv.symm

lemma missed_row (f : Fin n → Fin (n+1)) (hf : Function.Injective f) :
    ∃ (j : Fin (n+1)) (σ : Equiv.Perm (Fin n)), f = j.succAbove ∘ σ := by
  have hn : ¬ Function.Surjective f := by
    intro hs
    have h := Fintype.card_le_of_surjective f hs
    simp at h
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  choose g hg using fun i => Fin.exists_succAbove_eq (hj i)
  have hi : Function.Injective g := by
    intro i l h
    apply hf
    rw [← hg,← hg l,h]
  exact ⟨j,Equiv.ofBijective g ⟨hi,Finite.surjective_of_injective hi⟩,funext fun i => (hg i).symm⟩

lemma minor_bound {M L : Mat (n+1)} (h : L*M = 1) (f : Fin n → Fin (n+1)) :
    ((rest M).submatrix f id).det.natAbs ≤ radius (L 0) := by
  by_cases hf : Function.Injective f
  · obtain ⟨j,σ,hσ⟩ := missed_row f hf
    have he : ((rest M).submatrix f id) =
        ((rest M).submatrix j.succAbove id).submatrix σ id := by rw [hσ]; rfl
    rw [he,det_permute,Int.natAbs_mul,Int.cast_id,Int.units_natAbs,one_mul,unimodular_minor h]
    exact inBox_radius _ j
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i,j,he,hij⟩ := hf
  rw [det_zero_of_row_eq hij (by funext l; simp [he])]
  simp

end Schinzel.Intermediate
