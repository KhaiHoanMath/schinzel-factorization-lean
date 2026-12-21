module

public import Schinzel.IntermediateMatrix

@[expose] public section

/-!
# Intermediate factorization of primitive directions

Given a prescribed power, the cost of the intermediate change of
variables is smaller by that power than the new shortest relation.
The latter still dominates a fixed positive power of the original
radius. A primitive direction of large radius rules out rank one.
-/

namespace Schinzel
open Matrix
open scoped Matrix

namespace Intermediate

/-- Select an integer root from below, with strict inequality at
the lower end. -/
lemma choose_scale {b D R : ℕ} (hb : 2 ≤ b) (hD : 1 ≤ D) (hR : b^D < R) :
    ∃ X : ℕ, b ≤ X ∧ X^D < R ∧ R ≤ X^(2*D) := by
  let P (x : ℕ) := x^D < R
  let X := Nat.findGreatest P R
  have hbR := (Nat.le_self_pow (show D ≠ 0 by omega) b).trans hR.le
  have hbX : b ≤ X := Nat.le_findGreatest (P := P) hbR hR
  have hx : X^D < R := Nat.findGreatest_spec (P := P) hbR hR
  have hxR := (Nat.le_self_pow (show D ≠ 0 by omega) X).trans_lt hx
  have h' : R ≤ (X+1)^D := le_of_not_gt
    (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self X) hxR)
  refine ⟨X,hbX,hx,h'.trans ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [sq]
  have h := Nat.mul_le_mul_right X (show 2 ≤ X by omega)
  omega

lemma radius_rank_one {s : ℕ} (hs : s ≤ 1) {w : Vec s} (hw : coordGcd w = 1) :
    radius w ≤ 1 := by
  match s with
  | 0 => simp [radius]
  | 1 => simpa [radius,coordGcd,Finset.univ_unique] using hw.le
  | _+2 => omega

lemma column_factor {n s : ℕ} (a : Vec n) (V : Rect n s) (W : Rect s 1)
    (h : V * W = Matrix.of fun i (_ : Fin 1) => a i) :
    V *ᵥ W.col 0 = a := funext fun i => congrArg (fun Z => Z i 0) h

lemma column_relations {M s : ℕ} {W : Rect s 1} (h : NoShortRows M W) :
    NoShortRelation M (W.col 0) := by
  intro v hv hb hz
  apply h v hv hb
  funext j
  rw [Subsingleton.elim j 0]
  exact hz

end Intermediate

/-- A primitive line in a split lattice of controlled size. Both
the new rank and the exponent `A` are independent of any choice
of basis of the original orthogonal lattice. -/
theorem exists_intermediate_line (n k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∃ N : ℕ, ∀ a : Vec n, N < radius a → coordGcd a = 1 →
    ∃ (s T M : ℕ) (V : Rect n s) (L : Rect s n) (w : Vec s),
      2 ≤ s ∧ s ≤ n ∧ 1 ≤ T ∧ 1 ≤ M ∧ L * V = 1 ∧ V *ᵥ w = a ∧ coordGcd w = 1 ∧
      entryBound T V ∧ entryBound T L ∧ T^k ≤ M ∧ radius a ≤ M^A ∧ NoShortRelation M w := by
  obtain ⟨D,hd,hD⟩ := exists_intermediate_matrix n k
  refine ⟨2*D,by omega,(n+2)^D,?_⟩
  intro a ha hg
  obtain ⟨X,hx,hX,hr⟩ := Intermediate.choose_scale (by omega) hd ha
  obtain ⟨s,T,M,V,L,W,hs,ht,hm,hLV,hW,hV,hL,hTm,hTx,_,hrows⟩ :=
    hD X hx (Matrix.of fun i (_ : Fin 1) => a i)
  have hw := Intermediate.column_factor a V W hW
  have hgw : coordGcd (W.col 0) = 1 := by rw [← coordGcd_mulVec hLV, hw, hg]
  refine ⟨s,T,M,V,L,W.col 0,?_,hs,ht,by omega,hLV,hw,hgw,hV,hL,hTm,
    hr.trans (Nat.pow_le_pow_left hm _),Intermediate.column_relations hrows⟩
  by_contra! hs'
  have : radius a ≤ X^D := calc
    _ ≤ s*T*radius (W.col 0) := hw ▸ hV.radius_mulVec (W.col 0)
    _ ≤ 1*T*1 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
      (Intermediate.radius_rank_one (by omega) hgw)
    _ ≤ X^D := by simpa using hTx
  exact (Nat.not_le.mpr hX) this

end Schinzel
