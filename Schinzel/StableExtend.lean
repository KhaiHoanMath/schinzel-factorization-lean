module

public import Schinzel.Descent

@[expose] public section

/-!
# Stability after adjoining an unused variable

The images under U of the padded exponent vectors lie in the kernel
of the first column of the adjugate. A basis of this kernel extends to
a unimodular basis W. In these new coordinates the exponent map on the
padded variables is given by a nonsingular matrix H of the original
size. The same change of coordinates sends the given direction into
the range of H after deleting its first entry.
-/

noncomputable section
namespace Schinzel
open Matrix
open scoped Matrix
variable {K : Type*} [Field K] {n : ℕ}

/-- The lower rows of a nonsingular integral matrix factor through
the lower rows of a unimodular matrix. -/
theorem factor_padded_rows {U : Mat (n+1)} (hu : U.det ≠ 0) :
    ∃ (H : Mat n) (W : Mat (n+1)), H.det ≠ 0 ∧ IsUnit W.det ∧
      ∀ v : Vec n, pad n v ᵥ* U = pad n (v ᵥ* H) ᵥ* W := by
  let π : Vec (n+1) →+ ℤ :=
    { toFun := fun x => x 0
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ℓ := π.comp U.adjugate.vecMulLinear.toAddMonoidHom
  have key (v : Vec (n+1)) : ℓ (v ᵥ* U) = U.det * v 0 := by
    change ((v ᵥ* U) ᵥ* U.adjugate) 0 = _
    rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
    rfl
  have hℓ : ℓ ≠ 0 := by
    intro he
    have h := key 1
    rw [he, AddMonoidHom.zero_apply, Pi.one_apply, mul_one] at h
    exact hu h.symm
  obtain ⟨W, hw, hk⟩ := weight_basis hℓ
  let H : Mat n := (U * W⁻¹).submatrix Fin.succ Fin.succ
  have hfac (v : Vec n) : pad n v ᵥ* U = pad n (v ᵥ* H) ᵥ* W := by
    obtain ⟨w,he⟩ := hk (pad n v ᵥ* U) (by rw [key, pad_zero, mul_zero])
    have ht : Fin.tail ((pad n v ᵥ* U) ᵥ* W⁻¹) = v ᵥ* H := by
      rw [vecMul_vecMul]
      ext i
      simp [Fin.tail, H, vecMul, dotProduct, Fin.sum_univ_succ]
    rw [← he, vecMul_vecMul, mul_nonsing_inv W hw, vecMul_one] at ht
    have hwt : w = v ᵥ* H := (show Fin.tail (pad n w) = w from funext (pad_succ w)).symm.trans ht
    rw [← hwt, he]
  refine ⟨H,W,?_,hw,hfac⟩
  intro hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  apply hv
  apply pad_injective n
  apply exponent_injective hu
  change pad n v ᵥ* U = pad n 0 ᵥ* U
  rw [hfac, he, map_zero, zero_vecMul, zero_vecMul]

/-- A stability test in one extra variable reduces to the stability
test on the original equation in the projected direction. -/
theorem stableAlong_extend {F : Laurent K n} {a : Vec (n+1)}
    (hs : StableAlong F (Fin.tail a)) : StableAlong (extend F) a := by
  rintro U hu ⟨b,hb⟩
  change U *ᵥ b = a at hb
  obtain ⟨H,W,hh,hw,hfac⟩ := factor_padded_rows hu
  have hdir : H *ᵥ Fin.tail (W *ᵥ b) = Fin.tail a := by
    have he (v : Vec n) : dotProduct v (Fin.tail a) =
        dotProduct v (H *ᵥ Fin.tail (W *ᵥ b)) := by
      rw [← hb, ← dotProduct_pad, dotProduct_mulVec, hfac, ← dotProduct_mulVec,
        dotProduct_pad, dotProduct_mulVec]
    ext i
    simpa only [single_dotProduct, one_mul] using (he (Pi.single i 1)).symm
  have hp : pull U (extend F) = pull W (extend (pull H F)) := by
    clear hs
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h k => rw [map_add, map_add, map_add, map_add, map_add, h, k]
    | single v c => rw [extend_single, pull_single, pull_single, extend_single, pull_single, hfac]
  rw [hp]
  exact (MulEquiv.irreducible_iff (changeVariables (K := K) W hw)).mpr
    (irreducible_extend_iff.mpr (hs H hh ⟨_, hdir⟩))

theorem stableAlong_extend_iff {F : Laurent K n} {a : Vec (n+1)} :
    StableAlong (extend F) a ↔ StableAlong F (Fin.tail a) := by
  refine ⟨?_, stableAlong_extend⟩
  rintro hs U hu ⟨b,hb⟩
  change U *ᵥ b = Fin.tail a at hb
  have hi := hs (extendMatrix U) (by rw [det_extendMatrix]; exact hu)
    ⟨Fin.cons (a 0) b, by
      change extendMatrix U *ᵥ Fin.cons (a 0) b = a
      rw [extendMatrix_direction, hb, Fin.cons_self_tail]⟩
  rw [pull_extend] at hi
  exact irreducible_extend_iff.mp hi

end Schinzel
