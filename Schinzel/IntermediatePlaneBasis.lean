module

public import Schinzel.IntermediateReduced
public import Schinzel.FibreFunctionField

@[expose] public section

/-!
# Reduction of a two-dimensional lattice

The two coefficient columns expressing the old generators in the
new basis have determinant of absolute value one. The length product
is bounded by twice the largest absolute two-row minor.
-/

namespace Schinzel
open Matrix Intermediate
open scoped Matrix

variable {n : ℕ}

theorem reduced_plane_basis {u h : Vec n} (hi : Function.Injective (planeColumns u h).mulVec) :
    ∃ (b c : Vec n) (s t k l : ℤ) (i j : Fin n),
      u = s • b + t • c ∧ h = k • b + l • c ∧
      (s*l-k*t = 1 ∨ s*l-k*t = -1) ∧
      radius b * radius c ≤ 2 * (u i*h j-u j*h i).natAbs := by
  let M := planeColumns u h
  obtain ⟨B,f,hB,hprod⟩ := reduced_basis M hi
  obtain ⟨C,hC⟩ := hB.exists_right_inv
  have he : M*B*C = M := by rw [Matrix.mul_assoc,hC,Matrix.mul_one]
  let b := (M*B).col 0
  let c := (M*B).col 1
  refine ⟨b,c,C 0 0,C 1 0,C 0 1,C 1 1,f 0,f 1,?_,?_,?_,?_⟩
  · funext i
    have h₀ := congrArg (fun Z => Z i 0) he.symm
    simpa [M,planeColumns,b,c,Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using h₀
  · funext i
    have h₁ := congrArg (fun Z => Z i 1) he.symm
    simpa [M,planeColumns,b,c,Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using h₁
  · have hu : IsUnit C := ⟨⟨C,B,mul_eq_one_comm.mp hC,hC⟩,rfl⟩
    have hd := Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det C).mp hu)
    rwa [det_fin_two] at hd
  · change radius ((M*B).col 0) * radius ((M*B).col 1) ≤ _
    have hdet : (M.submatrix f id).det = u (f 0)*h (f 1)-u (f 1)*h (f 0) := by
      simp [det_fin_two,M,planeColumns,mul_comm]
    rw [lengths,Fin.prod_univ_two,hdet] at hprod
    exact hprod

end Schinzel
