module

public import Schinzel.LiftSectionScale

@[expose] public section

/-!
# Return from the intermediate lattice to the ambient plane

The degree and the coefficient width are measured on the images of the
two columns, not in the auxiliary coordinates. The error is small enough
that multiplying the larger projected degree by the spacing B loses only
a factor of two, independently of the change of basis.
-/

namespace Schinzel.SectionLift

open Real Matrix

set_option exponentiation.threshold 1100

variable {n s B C Q : ℕ} {a c r : Vec n}

theorem width_gap {V : Rect n s} {r : Vec s} (hV : entryBound Q V)
    (hC : 8*C*s ≤ Q) (hq : 2 ≤ Q) (hs : 2 ≤ s) (hp : 0 < radius r)
    (h : radius r*Q^1003 ≤ 4*B) :
    C*(radius (V *ᵥ r)+1)*Q^1000 ≤ B := by
  have hq' : 0 < Q := by omega
  have hs' : 0 < s := by omega
  have hi : 0 < s*Q*radius r := by positivity
  have hr : radius (V *ᵥ r)+1 ≤ 2*(s*Q*radius r) := by
    have := hV.radius_mulVec r
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
  calc
    _ ≤ 4*(C*(2*(s*Q*radius r))*Q^1000) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))
    _ = radius r*(Q^1000 * Q)*(8*C*s) := by ring
    _ ≤ radius r*(Q^1000 * Q)*Q := Nat.mul_le_mul_left _ hC
    _ = radius r*Q^1002 := by rw [mul_assoc (radius r), ← pow_succ Q 1000, ← pow_succ Q 1001]
    _ ≤ radius r*Q^1003 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq' (by decide))
    _ ≤ _ := h

private theorem image_size (ha : a = r + (B:ℤ) • c) (hr : 2*radius r ≤ B) :
    radius c*B ≤ 2*radius a := by
  by_cases h : radius c = 0
  · simp [h]
  have h₁ : B ≤ radius c*B := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
  have h₂ : radius c*B ≤ radius a + radius r := by
    have hn : Finset.univ.Nonempty (α := Fin n) := by
      by_contra! hn
      exact h (by simp [radius,hn])
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ hn (fun i => (c i).natAbs)
    change radius c = _ at hi
    have hx : c i*(B:ℤ) = a i - r i := by rw [ha]; simp [mul_comm]
    rw [hi, ← Int.natAbs_natCast B, ← Int.natAbs_mul, hx]
    exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (inBox_radius a i) (inBox_radius r i))
  omega

theorem plane_range {H : ℕ} (hC : 1 ≤ C) (hq : 240 ≤ Q) (hcq : 4*C ≤ Q)
    (hl : 16*log 4 ≤ log Q) (hv : ((H+1:ℕ):ℝ)*log Q ≤ Q)
    (ha : a = r + (B:ℤ) • c) (hN : radius a ≤ Q^H) (hB : 0 < B)
    (hg : C*(radius r+1)*Q^1000 ≤ B) (m : ℕ) (hm : 0 < m) (hm' : m ≤ C*radius c) :
    PlaneRange m B (C*(radius r+1)) Q ∧ m*B ≤ 2*C*radius a := by
  have h₂ : 2 ≤ Q^1000 :=
    (show 2 ≤ Q by omega).trans (Nat.le_self_pow (by decide) Q)
  have hr : 2*radius r ≤ B := by
    rw [mul_comm]
    exact (Nat.mul_le_mul (show radius r ≤ C*(radius r+1) from
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hC)) h₂).trans hg
  have hsize : m*B ≤ 2*C*radius a := calc
    _ ≤ C*radius c*B := Nat.mul_le_mul_right _ hm'
    _ ≤ C*(2*radius a) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (image_size ha hr)
    _ = _ := by ring
  refine ⟨⟨by positivity,hg,hq,hl,?_⟩,hsize⟩
  have hvol : 2*m*B ≤ Q^(H+1) := calc
    _ ≤ 2*(2*C*radius a) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hsize
    _ = radius a*(4*C) := by ring
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul hN hcq
  rw [← log_pow] at hv
  exact (log_le_log (by positivity) (by exact_mod_cast hvol)).trans hv

end Schinzel.SectionLift
