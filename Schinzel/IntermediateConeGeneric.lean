module

public import Schinzel.IntermediateConeBasis
public import Schinzel.IntermediateModulus
public import Schinzel.RankInductionLine

@[expose] public section

/-!
# Nonsingularity, positivity and transfer of genericity

A degenerate cone basis would have a short nonzero integral normal.
The same short-ray lemma supplies such a normal for a singular square
matrix. Once the determinant is nonzero, the adjugate transfers short
relations in the new coordinates to bounded relations on the input.
-/

namespace Schinzel.Cone
open Matrix
open scoped Matrix

variable {n A R D H k : ℕ} {V : Mat n} {c w : Vec n}

lemma singular_short (hr : Small n R) (hd : n+2 ≤ D)
    (hv : entryBound D V) (hs : V.det = 0) :
    ∃ y : Vec n, y ≠ 0 ∧ inBox (D^R) y ∧ y ᵥ* V = 0 := by
  let S := Finset.univ.image V.col ∪ Finset.univ.image (fun j => - V.col j)
  have hS : bound D S := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact fun i => hv i j
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact fun i => by simpa using hv i j
  obtain ⟨x,hx,hxv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hs
  have hx' (j : Fin n) : V.col j ⬝ᵥ x = 0 := by
    rw [dotProduct_comm]
    exact congrFun hxv j
  have hc : Inside S x := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact (hx' j).ge
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    rw [neg_dotProduct,hx',neg_zero]
  obtain ⟨y,hy,hb,h⟩ := hr D S x hd hS hx hc
  refine ⟨y,hy,hb,?_⟩
  funext j
  have h₁ := h (V.col j) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have h₂ := h (-V.col j) (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun j => -V.col j) (Finset.mem_univ j)))
  rw [neg_dotProduct,neg_nonneg] at h₂
  rw [Matrix.vecMul_apply,dotProduct_comm]
  exact le_antisymm h₂ h₁

lemma nonsingular (hr : Small n R) (hd : n+2 ≤ D) (ha : 1 ≤ A)
    (hv : entryBound (D^A) V) (he : V *ᵥ w = (k : ℤ) • c) (hk : 1 ≤ k)
    (hc : NoShortRelation (D^(A*R)) c) : V.det ≠ 0 := by
  intro hz
  have hD : n+2 ≤ D^A := hd.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨y,hy,hb,hz'⟩ := singular_short hr hD hv hz
  rw [pow_mul] at hc
  apply hc y hy hb
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (show k ≠ 0 by omega))
  rw [mul_zero,← smul_eq_mul,← dotProduct_smul,← he,dotProduct_mulVec,hz',zero_dotProduct]

lemma adjugate_bound (hd : n+2 ≤ D) (hv : entryBound (D^A) V) :
    entryBound (D^((A+1)*n)) V.adjugate := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro i j
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix,Int.natAbs_mul,Int.natAbs_pow,
      Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
    have hs : entryBound (D^A) (V.submatrix j.succAbove i.succAbove) :=
      fun x y => hv _ _
    calc
      _ ≤ n.factorial * (D^A)^n := hs.det
      _ ≤ D^n * (D^A)^n := Nat.mul_le_mul_right _
        ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _))
      _ = D^((A+1)*n) := by rw [pow_mul,pow_succ',mul_pow]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_succ _))

lemma transfer (hd : n+2 ≤ D) (hv : entryBound (D^A) V)
    (he : V *ᵥ w = (k : ℤ) • c) (hk : 1 ≤ k) (hdet : V.det ≠ 0)
    (hc : NoShortRelation (D^((A+1)*n+1)*H) c) : NoShortRelation H w := by
  intro y hy hb hz
  have hmul : (y ᵥ* V.adjugate) ᵥ* V = V.det • y := by
    rw [vecMul_vecMul,adjugate_mul,vecMul_smul,vecMul_one]
  have hne : y ᵥ* V.adjugate ≠ 0 := by
    intro h
    rw [h,zero_vecMul] at hmul
    exact smul_ne_zero hdet hy hmul.symm
  apply hc _ hne
  · intro i
    rw [pow_succ' D ((A+1)*n)]
    exact ((adjugate_bound hd hv).restrict hb i).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (show k ≠ 0 by omega))
  rw [mul_zero,← smul_eq_mul,← dotProduct_smul,← he,dotProduct_mulVec,hmul,
    smul_dotProduct,hz,smul_zero]

lemma positive (h : NoShortRelation H w) (hh : 1 ≤ H) (hw : ∀ i, 0 ≤ w i) :
    ∀ i, 0 < w i := by
  intro i
  have he := h (Pi.single i 1) (by simp) (by
    intro j
    by_cases hj : j = i
    · simpa [hj] using hh
    simp [hj])
  rw [single_dotProduct,one_mul] at he
  exact lt_of_le_of_ne (hw i) he.symm

end Schinzel.Cone
