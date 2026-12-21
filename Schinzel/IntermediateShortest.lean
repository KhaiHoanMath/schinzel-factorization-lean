module

public import Schinzel.IntermediateHeight

@[expose] public section

/-!
# The first column in a reduced lattice basis

We minimize the sup norm over nonzero coefficient vectors and make a
unimodular change of basis placing a shortest vector first. Projecting
away from a largest coordinate of this vector will allow induction
without real inner products.
-/

namespace Schinzel.Intermediate
open Matrix
open scoped Matrix

variable {n r : ℕ} {M : Rect n r}

lemma injective_unit {B : Mat r} (hi : Function.Injective M.mulVec) (hb : IsUnit B) :
    Function.Injective (M*B).mulVec := by
  intro x y h
  rw [← mulVec_mulVec,← mulVec_mulVec] at h
  exact Matrix.mulVec_injective_of_isUnit hb (hi h)

lemma col_ne_zero (hi : Function.Injective M.mulVec) (i : Fin r) : M.col i ≠ 0 := by
  intro h
  have he := hi (((M.mulVec_single_one i).trans h).trans (M.mulVec_zero).symm)
  simp at he

lemma radius_pos_of_ne_zero {x : Vec n} (hx : x ≠ 0) : 0 < radius x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact (Int.natAbs_pos.mpr hi).trans_le (inBox_radius x _)

lemma pivot {x : Vec n} (hx : x ≠ 0) :
    ∃ i : Fin n, x i ≠ 0 ∧ (x i).natAbs = radius x := by
  obtain ⟨j,_⟩ := Function.ne_iff.mp hx
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j,Finset.mem_univ _⟩
    (fun k => (x k).natAbs)
  exact ⟨i,Int.natAbs_pos.mp (hi ▸ radius_pos_of_ne_zero hx),hi.symm⟩

lemma shortest_coefficients (M : Rect n (r+1)) :
    ∃ x : Vec (r+1), x ≠ 0 ∧ ∀ y : Vec (r+1), y ≠ 0 → radius (M *ᵥ x) ≤ radius (M *ᵥ y) := by
  classical
  let P (N : ℕ) := ∃ x, x ≠ 0 ∧ radius (M *ᵥ x) = N
  have h : ∃ N, P N := ⟨_,Pi.single 0 1,by simp,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec h
  exact ⟨x,hx,fun y hy => he.trans_le (Nat.find_min' h ⟨y,hy,rfl⟩)⟩

lemma first_column {x : Vec (r+1)} (hx : x ≠ 0) :
    ∃ (B : Mat (r+1)) (d : ℤ), IsUnit B ∧ d ≠ 0 ∧ x = d • B.col 0 := by
  let A := radius x + r + 2
  obtain ⟨U,L,d,hLU,_,_,_,he⟩ :=
    row_change (A := A) (by unfold A; omega) (by unfold A; omega)
      (show inBox A x from fun i => (inBox_radius x i).trans (by unfold A; omega))
  have hunit : IsUnit Lᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact ⟨⟨L,U,hLU,mul_eq_one_comm.mp hLU⟩,rfl⟩
  refine ⟨Lᵀ,d,hunit,first_index hLU hx he,?_⟩
  funext i
  have h := he (L *ᵥ (Pi.single i 1))
  rw [mulVec_mulVec,mul_eq_one_comm.mp hLU,one_mulVec,mulVec_single_one] at h
  simpa [dotProduct_single] using h

/-- No nonzero vector in the new lattice basis is shorter than
the first basis vector. -/
def Shortest (P : Rect n (r+1)) : Prop :=
  ∀ y, y ≠ 0 → radius (P.col 0) ≤ radius (P *ᵥ y)

theorem exists_shortest_first (M : Rect n (r+1)) :
    ∃ B : Mat (r+1), IsUnit B ∧ Shortest (M*B) := by
  obtain ⟨x,hx,hm⟩ := shortest_coefficients M
  obtain ⟨B,d,hb,hd,he⟩ := first_column hx
  refine ⟨B,hb,?_⟩
  intro y hy
  have hz : B *ᵥ y ≠ 0 := fun h => hy (Matrix.mulVec_injective_of_isUnit hb
    (h.trans (Matrix.mulVec_zero B).symm))
  rw [← mulVec_mulVec]
  refine le_trans ?_ (hm _ hz)
  rw [he,mulVec_smul]
  have hc : (M*B).col 0 = M *ᵥ B.col 0 := rfl
  rw [hc]
  exact Finset.sup_le fun i _ => le_trans
    (by
      rw [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hd))
    (inBox_radius (d • M *ᵥ B.col 0) i)

end Schinzel.Intermediate
