module

public import Schinzel.IntermediateComplement
public import Schinzel.IntermediatePlaneBasis

@[expose] public section

/-!
# Reduced coordinates on the auxiliary two-dimensional torus

Deleting one row of a reduced relation basis leaves a two-dimensional
lattice. Its original generators are the primitive direction and a
dual column. A unimodular basis change gives the length saving by the
omitted row which is used in the critical-point count.
-/

namespace Schinzel
open Matrix Intermediate
open scoped Matrix

variable {n : ℕ} {B C : Mat (n+1)} {u : Vec (n+1)}

lemma dual_columns_injective (h : B*C = 1) (i : Fin n) :
    Function.Injective (planeColumns (C.col 0) (C.col i.succ)).mulVec := by
  let f : Fin 2 → Fin (n+1) := ![0,i.succ]
  let P := C.submatrix id f
  let D := B.submatrix f id
  have hf : Function.Injective f := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [f,(Fin.succ_ne_zero i).symm]
  have he : D * P = 1 := by
    unfold D P
    rw [← Matrix.submatrix_mul B C _ id _ Function.bijective_id,h]
    ext a b
    simp [Matrix.one_apply,hf.eq_iff]
  have hp : planeColumns (C.col 0) (C.col i.succ) = P := by
    ext a b
    fin_cases b <;> rfl
  rw [hp]
  exact split_injective he

/-- Any two-dimensional lattice arising from omission of a relation
has a short basis with integral inverse coordinates. -/
theorem reduced_omission (h : B*C = 1) (hu : C.col 0 = u)
    (hb : (∏ j : Fin n, radius (B j.succ)) ≤ 2^(n*(n-1)/2) * radius u)
    (i : Fin n) :
    ∃ (b c : Vec (n+1)) (s t k l : ℤ),
      u = s • b + t • c ∧ C.col i.succ = k • b + l • c ∧
      (s*l-k*t = 1 ∨ s*l-k*t = -1) ∧
      radius b * radius c * radius (B i.succ) ≤
        2 * (n+1).factorial * 2^(n*(n-1)/2) * radius u := by
  obtain ⟨b,c,s,t,k,l,p,q,h₁,h₂,hd,hsize⟩ := reduced_plane_basis (dual_columns_injective h i)
  refine ⟨b,c,s,t,k,l,hu.symm.trans h₁,h₂,hd,?_⟩
  refine (Nat.mul_le_mul_right _ hsize).trans ?_
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left 2 (complement_bound h i p q)).trans ?_
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)).trans_eq (by ring)

/-- All choices of an omitted relation use the same reduced basis. -/
theorem reduced_dual_basis (hu : coordGcd u = 1) :
    ∃ B C : Mat (n+1), B*C = 1 ∧ C.col 0 = u ∧
      (∏ j : Fin n, radius (B j.succ)) ≤ 2^(n*(n-1)/2) * radius u ∧
      ∀ i : Fin n, ∃ (b c : Vec (n+1)) (s t k l : ℤ),
        u = s • b + t • c ∧ C.col i.succ = k • b + l • c ∧
        (s*l-k*t = 1 ∨ s*l-k*t = -1) ∧
        radius b * radius c * radius (B i.succ) ≤
          2 * (n+1).factorial * 2^(n*(n-1)/2) * radius u := by
  obtain ⟨B,C,h,hc,hb⟩ := reduced_relations hu
  exact ⟨B,C,h,hc,hb,reduced_omission h hc hb⟩

end Schinzel
