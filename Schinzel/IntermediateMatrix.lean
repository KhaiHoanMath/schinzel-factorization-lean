module

public import Schinzel.IntermediateKernel

@[expose] public section

/-!
# Intermediate lattices at a prescribed scale

Starting with an integral matrix `U`, remove a short row relation, if
there is one, then increase the threshold and repeat in the kernel.
At most the ambient dimension many eliminations are needed. The
argument controls both the resulting frame and its left inverse.

The integer `k` prescribes the separation between the coefficient
bound `T` of this frame and the relation threshold `M` of the new
matrix. All exponents are independent of the number of columns.
-/

namespace Schinzel
open Matrix
open scoped Matrix

variable {n r k X D : ℕ}

namespace Intermediate

/-- `W` records the original columns in a split frame `V`. -/
def Decomposition (k X D : ℕ) (U : Rect n r) : Prop :=
  ∃ (s T M : ℕ) (V : Rect n s) (L : Rect s n) (W : Rect s r),
    s ≤ n ∧ 1 ≤ T ∧ X ≤ M ∧ L * V = 1 ∧ V * W = U ∧
    entryBound T V ∧ entryBound T L ∧ T^k ≤ M ∧ T ≤ X^D ∧ M ≤ X^D ∧ NoShortRows M W

lemma identity_decomposition {U : Rect n r} (hX : 1 ≤ X) (hD : 1 ≤ D)
    (hU : NoShortRows X U) : Decomposition k X D U := by
  have hxd := Nat.le_self_pow (show D ≠ 0 by omega) X
  exact ⟨n,1,X,1,1,U,le_rfl,le_rfl,le_rfl,one_mul _,Matrix.one_mul _,
    entryBound.identity le_rfl,entryBound.identity le_rfl,
    by simpa using hX,hX.trans hxd,hxd,hU⟩

lemma combine_sizes {B T M : ℕ} (hb : 0 < B)
    (hB : B^(2*k+1) ≤ M) (hT : T^(2*k) ≤ M) : (B*T)^k ≤ M := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  rw [← pow_mul, Nat.mul_comm k 2, mul_pow, sq M]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_right hb (Nat.le_succ _)).trans hB) hT

lemma step_decomposition {U : Rect (n+1) r} (hx : n+1+2 ≤ X)
    (h : ¬ NoShortRows X U)
    (ih : ∀ Y : ℕ, n+2 ≤ Y → ∀ {r} (Z : Rect n r), Decomposition (2*k) Y D Z) :
    Decomposition k X (4*n+1 + (4*n+1)*(2*k+1)*D) U := by
  let p := (4*n+1)*(2*k+1)
  have hx' : 0 < X := by omega
  have hp : 0 < p := Nat.mul_pos (by omega) (by omega)
  have hxy := Nat.le_self_pow hp.ne' X
  obtain ⟨V₀,L₀,W₀,hLV₀,hV₀,hL₀,hU⟩ := split_short_row (by omega) (by omega) h
  obtain ⟨s,T,M,V,L,W,hs,ht,hm,hLV,hW,hV,hL,hTm,hTx,hMx,hrows⟩ :=
    ih (X^p) (by omega) W₀
  let B := X^(4*n+1)
  have hb : 1 ≤ B := Nat.one_le_pow _ _ hx'
  refine ⟨s,B*T,M,V₀*V,L*L₀,W,by omega,one_le_mul_of_one_le_of_one_le hb ht,
    hxy.trans hm,?_,?_,?_,?_,?_,?_,?_,hrows⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc L₀, hLV₀, Matrix.one_mul, hLV]
  · rw [Matrix.mul_assoc,hW,← hU]
  · exact (hV₀.product hV).weaken (Nat.mul_le_mul_right _ (by
      rw [show B = X * X^(4*n) from pow_succ' _ _]
      exact Nat.mul_le_mul_right _ (by omega)))
  · apply (hL.product hL₀).weaken
    rw [mul_right_comm, show B = X * X^(4*n) from pow_succ' _ _]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · apply combine_sizes hb _ hTm
    rw [show B = X^(4*n+1) from rfl,← pow_mul]
    exact hm
  · rw [pow_add, pow_mul X p]
    exact Nat.mul_le_mul_left _ hTx
  · rw [pow_add, pow_mul X p]
    exact hMx.trans (Nat.le_mul_of_pos_left _ hb)

end Intermediate

/-- A quantitative intermediate frame, obtained by induction on the
ambient dimension. No full-rank assumption on `U` is needed. -/
theorem exists_intermediate_matrix (n k : ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ X : ℕ, n+2 ≤ X →
      ∀ {r} (U : Rect n r), Intermediate.Decomposition k X D U := by
  induction n generalizing k with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro X hx r U
    apply Intermediate.identity_decomposition (by omega) le_rfl
    intro v hv
    exact (hv (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
    obtain ⟨D,_,hD⟩ := ih (2*k)
    refine ⟨4*n+1 + (4*n+1)*(2*k+1)*D,by omega,?_⟩
    intro X hx r U
    by_cases h : NoShortRows X U
    · exact Intermediate.identity_decomposition (by omega) (by omega) h
    exact Intermediate.step_decomposition hx h hD

end Schinzel
