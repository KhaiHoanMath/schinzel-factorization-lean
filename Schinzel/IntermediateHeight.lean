module

public import Schinzel.IntermediateRank
public import Schinzel.IntermediateLine

@[expose] public section

/-!
# A height on rational subspaces

For an independent column family `U`, use the smallest common bound
on a basis of its saturation and a splitting of that basis. The bound
is intrinsic to the rational span. It replaces covolume in the
rank induction, where only polynomial comparisons are needed.
-/

namespace Schinzel
noncomputable section
open Matrix
open scoped Matrix

variable {n r s T X H : ℕ} {U : Rect n r} {V : Rect n s} {L : Rect s n} {W : Rect s r}

namespace Intermediate

lemma exists_entryBound (U : Rect n r) : ∃ X, entryBound X U :=
  ⟨Finset.univ.sup (fun i => radius (U i)),fun i j => (inBox_radius (U i) j).trans
    (Finset.le_sup (f := fun i => radius (U i)) (Finset.mem_univ i))⟩

lemma exists_contains (U : Rect n r) : ∃ X, Contains U X := by
  obtain ⟨B,_,hB⟩ := bounded_frame n
  obtain ⟨A,hA⟩ := exists_entryBound U
  exact ⟨(n+2+A)^B,hB U (by omega) (hA.weaken (by omega))⟩

lemma injective_right (hU : Function.Injective U.mulVec) (h : V*W = U) :
    Function.Injective W.mulVec := by
  intro x y hxy
  apply hU
  rw [← h,← mulVec_mulVec,← mulVec_mulVec,hxy]

lemma rank_le (hU : Function.Injective U.mulVec) : r ≤ n := by
  simpa [Module.finrank_pi] using
    (LinearMap.finrank_le_finrank_of_injective (f := U.mulVecLin) hU)

lemma det_ne_zero {B : Mat r} (hB : Function.Injective B.mulVec) : B.det ≠ 0 := by
  intro h
  obtain ⟨v,hv,hb⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  exact hv (hB (hb.trans (Matrix.mulVec_zero _).symm))

lemma split_injective (hLV : L*V = 1) : Function.Injective V.mulVec := by
  intro x y hxy
  have h := congrArg L.mulVec hxy
  rwa [mulVec_mulVec,mulVec_mulVec,hLV,one_mulVec,one_mulVec] at h

/-- Restrict to a finite-index subgroup without changing containment
in a split lattice. -/
theorem contains_mul_iff {B : Mat r} (hB : B.det ≠ 0) :
    Contains (U*B) T ↔ Contains U T := by
  constructor
  · rintro ⟨ht,s,V,L,W,hs,hLV,hW,hV,hL⟩
    refine ⟨ht,s,V,L,L*U,hs,hLV,?_,hV,hL⟩
    have h : V*(L*U)*B = U*B := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, lift_columns hLV hW, hW]
    ext i j
    have he : (V*(L*U)-U) i ᵥ* B = 0 := by
      change ((V*(L*U)-U)*B) i = 0
      rw [Matrix.sub_mul,h,sub_self]
      rfl
    exact sub_eq_zero.mp (congrFun (Matrix.eq_zero_of_vecMul_eq_zero hB he) j)
  · rintro ⟨ht,s,V,L,W,hs,hLV,hW,hV,hL⟩
    exact ⟨ht,s,V,L,W*B,hs,hLV,by rw [← Matrix.mul_assoc,hW],hV,hL⟩

end Intermediate

open scoped Classical in
/-- Least common bound on a split frame of dimension at most `r`
containing the columns and a left inverse to the frame. -/
def frameHeight (U : Rect n r) : ℕ := Nat.find (Intermediate.exists_contains U)

lemma frameHeight.spec (U : Rect n r) : Intermediate.Contains U (frameHeight U) := by
  classical
  exact Nat.find_spec (Intermediate.exists_contains U)

lemma frameHeight.le (h : Intermediate.Contains U T) : frameHeight U ≤ T := by
  classical
  exact Nat.find_min' (Intermediate.exists_contains U) h

theorem frameHeight.mul {B : Mat r} (hB : B.det ≠ 0) : frameHeight (U*B) = frameHeight U :=
  le_antisymm (le ((Intermediate.contains_mul_iff hB).mpr (spec _)))
    (le ((Intermediate.contains_mul_iff hB).mp (spec _)))

/-- For independent columns the minimum is attained by a basis
of the saturation, and the transition matrix is nonsingular. -/
theorem exists_split_basis (hU : Function.Injective U.mulVec) :
    ∃ (V : Rect n r) (L : Rect r n) (W : Mat r), L*V = 1 ∧ V*W = U ∧ W.det ≠ 0 ∧
      entryBound (frameHeight U) V ∧ entryBound (frameHeight U) L := by
  obtain ⟨_,s,V,L,W,hs,hLV,hW,hV,hL⟩ := frameHeight.spec U
  have hi := Intermediate.injective_right hU hW
  have he := Nat.le_antisymm hs (Intermediate.rank_le hi)
  subst s
  exact ⟨V,L,W,hLV,hW,Intermediate.det_ne_zero hi,hV,hL⟩

/-- In codimension at least one, generic directions force the
height of every containing lattice to diverge. -/
theorem NoShortRows.frameHeight_limit (hr : r < n) (h : NoShortRows H U) :
    H < 2*(n*frameHeight U+1)^r := by
  obtain ⟨_,s,V,L,W,hs,_,hW,hV,_⟩ := frameHeight.spec U
  rw [← hW] at h
  exact (h.factor.limit (lt_of_le_of_lt hs hr) hV).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hs))

/-- An intermediate frame with strict increase in rank for large
height. The scale works simultaneously for all finite-index
sublattices of the input. -/
theorem exists_strict_intermediate (n k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∃ N : ℕ, ∀ {r} (U : Rect n r), N < frameHeight U →
    ∃ (s T M : ℕ) (V : Rect n s) (L : Rect s n) (W : Rect s r),
      r < s ∧ s ≤ n ∧ 1 ≤ T ∧ 1 ≤ M ∧ L * V = 1 ∧ V * W = U ∧
      entryBound T V ∧ entryBound T L ∧ T^k ≤ M ∧ T < frameHeight U ∧
      M < frameHeight U ∧ frameHeight U ≤ M^A ∧
      ∀ B : Mat r, B.det ≠ 0 → NoShortRows M (W*B) := by
  obtain ⟨D,hd,hD⟩ := exists_intermediate_matrix n k
  refine ⟨2*D,by omega,(n+2)^D,?_⟩
  intro r U hu
  obtain ⟨X,hx,hX,hr⟩ := Intermediate.choose_scale (by omega) hd hu
  obtain ⟨s,T,M,V,L,W,hs,ht,hm,hLV,hW,hV,hL,hTm,hTx,hMx,hrows⟩ := hD X hx U
  refine ⟨s,T,M,V,L,W,?_,hs,ht,by omega,hLV,hW,hV,hL,hTm,hTx.trans_lt hX,hMx.trans_lt hX,
    hr.trans (Nat.pow_le_pow_left hm _),?_⟩
  · by_contra! hle
    exact (hTx.trans_lt hX).not_ge (frameHeight.le ⟨ht,s,V,L,W,hle,hLV,hW,hV,hL⟩)
  intro B hB v hv hb hz
  rw [← vecMul_vecMul] at hz
  exact hrows v hv hb (Matrix.eq_zero_of_vecMul_eq_zero hB hz)

end
end Schinzel
