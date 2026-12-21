module

public import Schinzel.StableResidue
public import Schinzel.Galois

@[expose] public section

/-!
# Pushing stability through an isogeny

If J is a pullback of Q along B, a stability test for Q along B a
pulls back to a test for J along a. The inverse image of the test
lattice is full rank, since it contains det(U) times the ambient lattice.
-/

namespace Schinzel

open Matrix
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ} {J Q : Laurent K n} {B : Mat n} {a : Vec n}

/-- An irreducible pullback forces irreducibility of the original equation. -/
theorem irreducible_of_pull_associated (hj : Irreducible J)
    (hb : B.det ≠ 0) (ha : Associated J (pull B Q)) : Irreducible Q := by
  have hi := ha.irreducible hj
  refine ⟨fun hu => hi.not_isUnit (hu.map (pull B)), ?_⟩
  intro P R he
  have hm := congrArg (pull B) he
  rw [map_mul] at hm
  exact (hi.isUnit_or_isUnit hm).imp (isUnit_pull_iff hb P).mp (isUnit_pull_iff hb R).mp

/-- The same descent works after passing to the algebraic closure. -/
theorem geometric_irreducible_of_pull_associated (hj : Irreducible (geometric J))
    (hb : B.det ≠ 0) (ha : Associated J (pull B Q)) : Irreducible (geometric Q) := by
  have he : Associated (geometric J) (geometric (pull B Q)) :=
    ha.map (AddMonoidAlgebra.mapRingHom (Vec n) (algebraMap K (AlgebraicClosure K)))
  rw [geometric_pull] at he
  exact irreducible_of_pull_associated hj hb he

/-- Refine a test lattice for B a by pulling it back along B. -/
theorem exists_common_refinement (hb : B.det ≠ 0) {U : Mat n} (hu : U.det ≠ 0)
    (h : B *ᵥ a ∈ U.mulVecLin.range) :
    ∃ V W : Mat n, V.det ≠ 0 ∧ W.det ≠ 0 ∧ a ∈ V.mulVecLin.range ∧ B * V = U * W := by
  let L := U.mulVecLin.range.comap B.mulVecLin
  let D := U.det • (1 : Mat n)
  have hd : D.det ≠ 0 := by
    rw [show D = U.det • (1 : Mat n) from rfl, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hu
  have hle : D.mulVecLin.range ≤ L := by
    rintro _ ⟨x, rfl⟩
    change B *ᵥ (D *ᵥ x) ∈ U.mulVecLin.range
    refine ⟨U.adjugate *ᵥ (B *ᵥ x), ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    rw [show D = U.det • (1 : Mat n) from rfl, smul_mulVec, one_mulVec, mulVec_smul]
  obtain ⟨V, hv, he⟩ := basis_of_range_le hd hle
  have hfac : (B * V).mulVecLin.range ≤ U.mulVecLin.range := by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← mulVec_mulVec]
    have hx : V.mulVecLin x ∈ L := he ▸ LinearMap.mem_range_self V.mulVecLin x
    exact hx
  obtain ⟨W, hw⟩ := exists_mul_of_range_le hfac
  have hw' : W.det ≠ 0 := by
    have hh : (B * V).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hb hv
    rw [hw, Matrix.det_mul] at hh
    exact right_ne_zero_of_mul hh
  exact ⟨V, W, hv, hw', by rw [he]; exact h, hw⟩

/-- Stability of a pullback at a implies stability of the original
equation in the image direction. -/
theorem StableAlong.push (hs : StableAlong J a) (hb : B.det ≠ 0)
    (ha : Associated J (pull B Q)) : StableAlong Q (B *ᵥ a) := by
  intro U hu h
  obtain ⟨V, W, hv, hw, ha', he⟩ := exists_common_refinement hb hu h
  have hass := ha.map (pull V)
  rw [← pull_mul, he, pull_mul] at hass
  exact irreducible_of_pull_associated (hs V hv ha') hw hass

end Schinzel
