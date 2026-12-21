module

public import Schinzel.GridWindows

@[expose] public section

/-!
# Frequencies close to a rational grid point
-/

namespace Schinzel.Grid
open Finset
variable {B Q q P j b : ℕ} [NeZero B]

/-- At the residue zero remove the zero frequency itself. -/
def nearWindow (B Q q b : ℕ) [NeZero B] : Finset (ZMod B) :=
  univ.filter fun j => (b ≠ 0 ∨ j ≠ 0) ∧ q*Q*radius j ≤ B + q*q*Q

theorem near_hit (hq : 0 < q) (hQ : 0 < Q) (x : ZMod B) (hx : x ≠ 0) {a : ℕ}
    (lo : a * B * Q ≤ x.val * q * Q + B) (hi : x.val * q * Q ≤ a * B * Q + B) :
    ∃ b ∈ range q, ∃ j ∈ nearWindow B Q q b,
      ((b * (B/q) : ℕ) : ZMod B) + j = x := by
  have hx' := x.val_lt
  have h₁ : a ≤ q := by
    by_contra! h
    have hf := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right B h)
    have ht := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hx' hq) hQ
    have hB : B ≤ B*Q := Nat.le_mul_of_pos_right _ hQ
    nlinarith only [hf, ht, lo, hB]
  rcases h₁.eq_or_lt with heq|ha
  · subst a
    refine ⟨0, mem_range.mpr hq, x, mem_filter.mpr ⟨mem_univ _, Or.inr hx, ?_⟩, by simp⟩
    rw [radius, ZMod.valMinAbs_natAbs_eq_min]
    apply (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
    rw [Nat.mul_sub]
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith only [lo, Nat.zero_le (q*q*Q)]
  let k := a * (B / q)
  have h₂ : k*q*Q ≤ a*B*Q := by
    dsimp only [k]
    rw [Nat.mul_assoc a (B/q) q]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
  have h₃ : a*B*Q ≤ k*q*Q + q*q*Q := by
    have hb := Nat.div_add_mod B q
    have hh := Nat.mul_le_mul ha.le (Nat.mod_lt B hq).le
    have he : a * B = k*q + a*(B%q) := by
      dsimp only [k]
      rw [Nat.mul_assoc a (B / q) q, Nat.mul_comm (B/q) q, ← Nat.mul_add, hb]
    rw [he, Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _
  refine ⟨a, mem_range.mpr ha, x - (k : ZMod B), mem_filter.mpr
    ⟨mem_univ _, ?_, ?_⟩, add_sub_cancel ..⟩
  · by_cases he : a = 0
    · right
      simpa [k, he] using hx
    · exact Or.inl he
  · have hd := radius_sub_cast (B := B) x.val k
    rw [ZMod.natCast_zmod_val] at hd
    apply (Nat.mul_le_mul_left _ hd).trans
    rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub, show q*Q*x.val = x.val*q*Q by ring,
      show q*Q*k = k*q*Q by ring]
    omega

theorem near_shift (hq : q ≤ Q) (hB : 2*Q^3 ≤ B) (hP : 2*P*Q^2 ≤ B)
    {x l : ZMod B} (hx : x ∈ nearWindow B Q q b) (hl : radius l ≤ P) :
    q*Q*radius (x+l) ≤ 2*B := by
  have h₁ := (mem_filter.mp hx).2.2
  have h₂ : 2*(q*q*Q) ≤ B := by
    apply le_trans _ hB
    rw [pow_succ, sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hq hq))
  have h₃ : 2*(q*Q*radius l) ≤ B := by
    apply le_trans _ hP
    rw [mul_comm (q*Q), ← mul_assoc, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul_right _ hq)
  have h₄ := Nat.mul_le_mul_left (q*Q) (radius_add x l)
  rw [Nat.mul_add] at h₄
  omega

end Schinzel.Grid
