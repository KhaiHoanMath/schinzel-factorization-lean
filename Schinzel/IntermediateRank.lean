module

public import Schinzel.IntermediateMatrix

@[expose] public section

/-!
# Rank and short integral relations

A box count bounds the first relation of a rectangular matrix with
more rows than columns. Consequently, if the separation exponent in
the intermediate factorization is large enough compared to the
ambient rank and the initial scale bounds the entries, the new
frame has at most as many columns as the input matrix.
-/

namespace Schinzel
open Matrix
open scoped Matrix

variable {n r s T X A H : ℕ} {U : Rect n r}

lemma NoShortRows.weaken (h : NoShortRows H U) (hle : X ≤ H) : NoShortRows X U :=
  fun v hv hb => h v hv fun i => (hb i).trans hle

lemma NoShortRows.factor {V : Rect n s} {W : Rect s r} (h : NoShortRows H (V*W)) :
    NoShortRows H V := by
  intro v hv hb hz
  apply h v hv hb
  rw [← vecMul_vecMul, hz, zero_vecMul]

/-- Distinct integral rows in the half-size box must have
distinct images. -/
theorem NoShortRows.box_count (hU : entryBound A U) (h : NoShortRows (2*X) U) :
    (2*X+1)^n ≤ (2*(n*A*X)+1)^r := by
  rw [← card_shortNormals, ← card_shortNormals]
  apply Finset.card_le_card_of_injOn (fun v => v ᵥ* U)
  · exact fun _ hv => mem_shortNormals.mpr (hU.restrict (mem_shortNormals.mp hv))
  intro v hv w hw he
  by_contra hne
  apply h (v-w) (sub_ne_zero.mpr hne)
  · intro i
    rw [Pi.sub_apply,two_mul]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add
      (mem_shortNormals.mp hv i) (mem_shortNormals.mp hw i))
  rw [sub_vecMul, sub_eq_zero]
  exact he

/-- An explicit upper bound on the first nonzero row relation. -/
theorem NoShortRows.limit (hr : r < n) (hU : entryBound A U) (h : NoShortRows H U) :
    H < 2*(n*A+1)^r := by
  let X := (n*A+1)^r
  by_contra! hX
  have hh : 2*(n*A*X)+1 ≤ (n*A+1)*(2*X+1) := by
    rw [add_mul,mul_add,one_mul,mul_one,mul_left_comm 2 (n*A) X]
    omega
  have hpow : (2*X+1)^(r+1) ≤ (n*A+1)^r * (2*X+1)^r := calc
    _ ≤ (2*X+1)^n := Nat.pow_le_pow_right (Nat.succ_pos _) hr
    _ ≤ (2*(n*A*X)+1)^r := (h.weaken hX).box_count hU
    _ ≤ ((n*A+1)*(2*X+1))^r := Nat.pow_le_pow_left hh _
    _ = _ := mul_pow _ _ _
  rw [pow_succ'] at hpow
  have hh' : 2*X+1 ≤ X := Nat.le_of_mul_le_mul_right hpow (Nat.pow_pos (Nat.succ_pos _))
  omega

namespace Intermediate

lemma lift_columns {V : Rect n s} {L : Rect s n} {W : Rect s r} (hLV : L*V = 1)
    (he : V*W = U) : L*U = W := by
  rw [← he, ← Matrix.mul_assoc,hLV,Matrix.one_mul]

lemma rank_limit {V : Rect n s} {L : Rect s n} {W : Rect s r}
    (h : V*W = U) (hLV : L*V = 1) (hL : entryBound T L)
    (hU : entryBound X U) (hn : n+2 ≤ X) (hs : s ≤ n)
    (hrows : NoShortRows H W) (hX : X^(5*n+1) ≤ H) (hT : T^(5*n+1) ≤ H) :
    s ≤ r := by
  by_contra! hr
  have hW : entryBound (n*T*X) W := lift_columns hLV h ▸ hL.product hU
  let B := max T X
  have ht : T ≤ B := le_max_left _ _
  have hx : X ≤ B := le_max_right _ _
  have hb : 2 ≤ B := by omega
  have hp : 0 < B := by omega
  have hlim : s*(n*T*X)+1 ≤ B^5 := calc
    _ ≤ B*(B*B*B)+1 := Nat.add_le_add_right (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) ht) hx)) _
    _ = B^4+1 := by ring
    _ ≤ B^4+B^4 := Nat.add_le_add_left (Nat.one_le_pow _ _ hp) _
    _ ≤ B^5 := by rw [← two_mul, pow_succ' B 4]; exact Nat.mul_le_mul_right _ hb
  have hbound : 2*(s*(n*T*X)+1)^r ≤ H := calc
    _ ≤ B*(B^5)^n := Nat.mul_le_mul hb
      ((Nat.pow_le_pow_left hlim r).trans (Nat.pow_le_pow_right (Nat.pow_pos hp) (by omega)))
    _ = B^(5*n+1) := by rw [pow_succ' B (5*n),pow_mul]
    _ ≤ H := by rcases le_total T X with h|h <;> simp [B,h,hX,hT]
  exact (hrows.limit hr hW).not_ge hbound

/-- Split frame of rank at most `r` containing all columns of `U`. -/
def Contains (U : Rect n r) (T : ℕ) : Prop :=
  1 ≤ T ∧ ∃ (s : ℕ) (V : Rect n s) (L : Rect s n) (W : Rect s r),
    s ≤ r ∧ L * V = 1 ∧ V * W = U ∧ entryBound T V ∧ entryBound T L

theorem bounded_frame (n : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {r X} (U : Rect n r), n+2 ≤ X → entryBound X U →
      Contains U (X^B) := by
  obtain ⟨D,hd,hD⟩ := exists_intermediate_matrix n (5*n+1)
  refine ⟨(5*n+1)*D,Nat.mul_pos (by omega) hd,?_⟩
  intro r X U hx hu
  have hx' := Nat.le_self_pow (show 5*n+1 ≠ 0 by omega) X
  obtain ⟨s,T,M,V,L,W,hs,ht,hm,hLV,hW,hV,hL,hTm,hTx,_,hrows⟩ :=
    hD (X^(5*n+1)) (by omega) U
  rw [pow_mul]
  exact ⟨ht.trans hTx,s,V,L,W,rank_limit hW hLV hL hu hx hs hrows hm hTm,
    hLV,hW,hV.weaken hTx,hL.weaken hTx⟩

end Intermediate

end Schinzel
