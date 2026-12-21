module

public import Schinzel.IntermediateBlock

@[expose] public section

/-!
# Splitting the kernel of a small integral row

A single row relation can be removed at polynomial cost. The two
bounds are simultaneous, one for the embedding of the kernel and the
other for an integral left inverse. In particular the embedding is
saturated, and passing to the smaller matrix does not change the
coordinate gcd of a direction.
-/

namespace Schinzel
open Matrix
open scoped Matrix

variable {n A r : ℕ}

namespace Intermediate

theorem row_change (hA : 2 ≤ A) (hn : n+1 ≤ A) {v : Vec (n+1)} (hv : inBox A v) :
    ∃ (U L : Mat (n+1)) (c : ℤ), L * U = 1 ∧
      entryBound (A^(4*n)) U ∧ entryBound (A^(4*n)) L ∧ c.natAbs ≤ A ∧
      ∀ x, v ⬝ᵥ (U *ᵥ x) = c * x 0 := by
  induction n with
  | zero =>
    refine ⟨1,1,v 0,one_mul _,entryBound.identity (by simp),entryBound.identity (by simp),
      hv 0,?_⟩
    intro x
    simp [dotProduct]
  | succ n ih =>
    obtain ⟨U,L,d,hLU,hU,hL,hd,he⟩ := ih (by omega)
      (show inBox A (tail v) from fun i => hv i.succ)
    obtain ⟨c,p,q,r,s,hc,hp,hq,hr,hs,hleft,hright,hdet⟩ := bezout_pair hA (hv 0) hd
    have hb : 1 ≤ A^(4*n) := Nat.one_le_pow _ _ (by omega)
    have h₃ : 1 ≤ A^3 := Nat.one_le_pow _ _ (by omega)
    refine ⟨keepFirst U * pair n p q r s,pair n s (-q) (-r) p * keepFirst L,c,
      ?_,?_,?_,hc,?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (keepFirst L), keepFirst_inverse hLU,
        Matrix.one_mul, pair_inverse hdet]
    · apply ((keepFirst_bound hb hU).product (pair_bound h₃ hp hq hr hs)).weaken
      calc
        _ ≤ A * A^(4*n) * A^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
        _ = _ := by rw [Nat.mul_succ, pow_add]; ring
    · apply ((pair_bound h₃ hs (by simpa using hq) (by simpa using hr) hp).product
        (keepFirst_bound hb hL)).weaken
      calc
        _ ≤ A * A^3 * A^(4*n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
        _ = _ := by rw [Nat.mul_succ, pow_add]; ring
    · intro x
      rw [← mulVec_mulVec, dot_cons, keepFirst_tail, keepFirst_zero, he, tail_apply,
        pair_zero, pair_one]
      linear_combination x 0*hleft + x (Fin.succ 0)*hright

theorem first_index {U L : Mat (n+1)} {v : Vec (n+1)} {c : ℤ} (hLU : L * U = 1)
    (hv : v ≠ 0) (he : ∀ x, v ⬝ᵥ (U *ᵥ x) = c * x 0) : c ≠ 0 := by
  intro hc
  apply hv
  funext i
  have h := he (L *ᵥ (Pi.single i 1))
  rw [mulVec_mulVec, mul_eq_one_comm.mp hLU, one_mulVec] at h
  simpa [dotProduct_single, hc] using h

/-- Dropping the first coordinate after an invertible change of basis.
The columns of the dropped matrix form a basis of the kernel because
the original column coefficients are recovered by the dropped inverse. -/
theorem split_kernel (hA : 2 ≤ A) (hn : n+1 ≤ A)
    {v : Vec (n+1)} (hv : v ≠ 0) (hbox : inBox A v) :
    ∃ (V : Rect (n+1) n) (D : Rect n (n+1)),
      D * V = 1 ∧ entryBound (A^(4*n)) V ∧ entryBound (A^(4*n)) D ∧
      ∀ y : Vec (n+1), v ⬝ᵥ y = 0 ↔ V *ᵥ (D *ᵥ y) = y := by
  obtain ⟨U,L,c,hLU,hU,hL,_,he⟩ := row_change hA hn hbox
  have hc := first_index hLU hv he
  let V := U.submatrix id Fin.succ
  let D := L.submatrix Fin.succ id
  refine ⟨V,D,?_,fun i j => hU i j.succ,fun i j => hL i.succ j,?_⟩
  · have h : D * V = (L * U).submatrix Fin.succ Fin.succ :=
      (Matrix.submatrix_mul L U Fin.succ id Fin.succ Function.bijective_id).symm
    rw [h,hLU]
    ext i j
    simp [Matrix.one_apply]
  intro y
  have hy : v ⬝ᵥ y = c * (L *ᵥ y) 0 := by
    have h := he (L *ᵥ y)
    rwa [mulVec_mulVec, mul_eq_one_comm.mp hLU, one_mulVec] at h
  constructor
  · intro hz
    have h0 := (mul_eq_zero.mp (hy.symm.trans hz)).resolve_left hc
    have h : U *ᵥ (L *ᵥ y) = y := by rw [mulVec_mulVec, mul_eq_one_comm.mp hLU, one_mulVec]
    funext i
    refine Eq.trans ?_ (congrFun h i)
    rw [mulVec, mulVec, dot_cons, h0, mul_zero, zero_add]
    rfl
  · intro h
    have h' := he (Fin.cons 0 (D *ᵥ y))
    have hm : U *ᵥ (Fin.cons 0 (D *ᵥ y)) = y := by
      funext i
      refine Eq.trans ?_ (congrFun h i)
      rw [mulVec, dot_cons, Fin.cons_zero, mul_zero, zero_add]
      simp only [dotProduct, tail_apply, Fin.cons_succ]
      rfl
    rwa [hm, Fin.cons_zero, mul_zero] at h'

end Intermediate

/-- Eliminate one bounded integral row relation on an arbitrary
rectangular matrix. The original columns are retained exactly. -/
theorem split_short_row {U : Rect (n+1) r} (hA : 2 ≤ A) (hn : n+1 ≤ A)
    (h : ¬ NoShortRows A U) :
    ∃ (V : Rect (n+1) n) (D : Rect n (n+1)) (W : Rect n r),
      D * V = 1 ∧ entryBound (A^(4*n)) V ∧ entryBound (A^(4*n)) D ∧ U = V * W := by
  unfold NoShortRows at h
  push Not at h
  obtain ⟨v,hv,hbox,hvU⟩ := h
  obtain ⟨V,D,hDV,hV,hD,he⟩ := Intermediate.split_kernel hA hn hv hbox
  refine ⟨V,D,D*U,hDV,hV,hD,?_⟩
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact ((he (U *ᵥ x)).mp (by rw [dotProduct_mulVec, hvU, zero_dotProduct])).symm

end Schinzel
