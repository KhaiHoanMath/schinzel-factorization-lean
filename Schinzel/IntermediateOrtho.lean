module

public import Schinzel.IntermediateCofactor

@[expose] public section

/-!
# A reduced integral basis of an orthogonal lattice

The output uses rows for the relation basis, with row zero pairing
to one with the primitive direction. Its unimodular inverse has the
direction itself as column zero. In this presentation omitting one
relation leaves precisely two columns of the inverse.
-/

namespace Schinzel
open Matrix
open scoped Matrix

variable {n : ℕ}

namespace Intermediate

lemma split_rest {M L : Mat (n+1)} (h : L*M = 1) :
    L.submatrix Fin.succ id * rest M = 1 := by
  unfold rest
  rw [← Matrix.submatrix_mul L M _ _ _ Function.bijective_id,h]
  ext i j
  simp [Matrix.one_apply]

lemma rest_mul (M : Mat (n+1)) (Q : Mat n) :
    rest (M*keepFirst Q) = rest M * Q := by
  ext i j
  change (M * shear 0 Q) i j.succ = _
  simp [shear_rest]

lemma keepFirst_row (M : Mat (n+1)) (Q : Mat n) : (keepFirst Q*M) 0 = M 0 :=
  funext fun i => keepFirst_zero Q (M.col i)

end Intermediate

open Intermediate

theorem reduced_relations {u : Vec (n+1)} (hu : coordGcd u = 1) :
    ∃ B C : Mat (n+1), B*C = 1 ∧ C.col 0 = u ∧
      (∏ j : Fin n, radius (B j.succ)) ≤ 2^(n*(n-1)/2) * radius u := by
  obtain ⟨L,M,hLM,hu'⟩ := unimodular_row hu
  obtain ⟨Q,f,hQ,hprod⟩ := reduced_basis _ (split_injective (split_rest hLM))
  obtain ⟨R,hR⟩ := hQ.exists_left_inv
  refine ⟨(M*keepFirst Q)ᵀ,(keepFirst R*L)ᵀ,?_,?_,?_⟩
  · rw [← transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L, hLM, Matrix.one_mul,
      keepFirst_inverse hR, transpose_one]
  · exact (keepFirst_row L R).trans hu'
  · change lengths (rest (M*keepFirst Q)) ≤ _
    rw [rest_mul,← hu',← defect_eq]
    exact hprod.trans (Nat.mul_le_mul_left _ (minor_bound hLM f))

/-- A character orthogonal to the first column is uniquely generated
by the nonzero-index rows of the inverse. -/
theorem relation_coordinates {B C : Mat (n+1)} (h : B*C = 1) (x : Vec (n+1)) :
    x ⬝ᵥ C.col 0 = 0 ↔ ∃! z : Vec n, z ᵥ* B.submatrix Fin.succ id = x := by
  have he : ∀ z : Vec n, (z ᵥ* B.submatrix Fin.succ id) ᵥ* C = Fin.cons 0 z := by
    intro z
    have hm : z ᵥ* B.submatrix Fin.succ id = (Fin.cons 0 z : Vec (n+1)) ᵥ* B := by
      funext i
      simp [vecMul,dotProduct,Fin.sum_univ_succ]
    rw [hm,vecMul_vecMul,h,vecMul_one]
  constructor
  · intro hx
    let y := x ᵥ* C
    have hy : (Fin.cons 0 (tail y) : Vec (n+1)) = y := by
      have hy₀ : y 0 = 0 := hx
      funext i
      cases i using Fin.cases <;> simp [hy₀]
    refine ⟨tail y,?_,?_⟩
    · have hz := congrArg (fun v => v ᵥ* B) (he (tail y))
      rw [vecMul_vecMul,mul_eq_one_comm.mp h,vecMul_one,hy] at hz
      exact hz.trans (by unfold y; rw [vecMul_vecMul,mul_eq_one_comm.mp h,vecMul_one])
    intro z hz
    have hh := he z
    rw [hz] at hh
    exact funext fun i => by simpa [y] using congrFun hh.symm i.succ
  rintro ⟨z,rfl,_⟩
  exact congrFun (he z) 0

end Schinzel
