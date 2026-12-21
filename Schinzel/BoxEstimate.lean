module

public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A cutoff for the box dimension argument

The first dimension inequality forces the rank, multiplied by `nD`,
to dominate the size of a face of the smaller box. The last inequality
bounds `B` times the rank by the size of a boundary layer of the larger box.
Comparing faces leaves a bound on `B` independent of either rank.
-/

namespace Schinzel

/-- Enlarge each side of a cube by `d`. Taking one slab for each
coordinate bounds the number of new points by the sum of the slab sizes. -/
theorem box_boundary_le (u d k : ℕ) :
    (u + d) ^ (k + 1) ≤ u ^ (k + 1) + d * (k + 1) * (u + d) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (u + d) ^ (k + 1 + 1) =
          (u + d) ^ (k + 1) * u + (u + d) ^ (k + 1) * d := by
            rw [pow_succ _ (k + 1), mul_add]
      _ ≤ (u ^ (k + 1) + d * (k + 1) * (u + d) ^ k) * u + (u + d) ^ (k + 1) * d :=
        Nat.add_le_add_right (Nat.mul_le_mul_right u ih) _
      _ = u ^ (k + 1 + 1) +
          (d * (k + 1) * (u + d) ^ k * u + (u + d) ^ (k + 1) * d) := by
            rw [add_mul, ← pow_succ, Nat.add_assoc]
      _ ≤ u ^ (k + 1 + 1) +
          (d * (k + 1) * (u + d) ^ k * (u + d) + (u + d) ^ (k + 1) * d) :=
        Nat.add_le_add_left (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (Nat.le_add_right u d)) _) _
      _ = u ^ (k + 1 + 1) + d * (k + 1 + 1) * (u + d) ^ (k + 1) := by
            rw [Nat.mul_assoc _ ((u + d) ^ k), ← pow_succ]
            ring

/-- An explicit bound on every positive box radius for which both
dimension inequalities hold. -/
theorem box_cutoff_bound (n C D B s r : ℕ)
    (hn : 0 < n) (hd : 0 < D) (hB : 0 < B)
    (h₁ : (2 * (C * B) + 1) ^ n ≤ (2 * n * (C * B) * D + 1) * s)
    (hs : s ≤ r)
    (h₂ : r * B + (2 * (2 * C * B) + 1) ^ n ≤ (2 * (2 * C * B + C) + 1) ^ n) :
    B ≤ 2 * C * n * 3 ^ (n - 1) * (n * D) := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k =>
    let A := 2 * (C * B) + 1
    let U := 2 * (2 * C * B) + 1
    have hA : 0 < A := Nat.succ_pos _
    have hM : 2 * (k + 1) * (C * B) * D + 1 ≤ (k + 1) * D * A := by
      calc
        _ ≤ 2 * (k + 1) * (C * B) * D + (k + 1) * D :=
          Nat.add_le_add_left (Nat.mul_pos hn hd) _
        _ = _ := by unfold A; ring
    have hface : A ^ k ≤ (k + 1) * D * r := by
      apply Nat.le_of_mul_le_mul_right _ hA
      rw [← pow_succ]
      exact h₁.trans ((Nat.mul_le_mul hM hs).trans_eq (Nat.mul_right_comm _ A r))
    have hr : 0 < r := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h, Nat.mul_zero] at hface
      exact (Nat.pow_pos hA).not_ge hface
    have hu : U + 2 * C ≤ 3 * A := by
      have hCB : C ≤ C * B := Nat.le_mul_of_pos_right C hB
      unfold U A
      rw [Nat.mul_assoc 2 C B]
      omega
    have hslab : r * B ≤ 2 * C * (k + 1) * (U + 2 * C) ^ k := by
      have he : 2 * (2 * C * B + C) + 1 = U + 2 * C := by unfold U; ring
      rw [he] at h₂
      apply Nat.le_of_add_le_add_right (b := U ^ (k + 1))
      exact h₂.trans ((box_boundary_le U (2 * C) k).trans_eq (Nat.add_comm _ _))
    apply Nat.le_of_mul_le_mul_left _ hr
    calc
      r * B ≤ 2 * C * (k + 1) * (U + 2 * C) ^ k := hslab
      _ ≤ 2 * C * (k + 1) * (3 * A) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
      _ = 2 * C * (k + 1) * 3 ^ k * A ^ k := by rw [mul_pow, ← Nat.mul_assoc]
      _ ≤ 2 * C * (k + 1) * 3 ^ k * ((k + 1) * D * r) := Nat.mul_le_mul_left _ hface
      _ = r * (2 * C * (k + 1) * 3 ^ (k + 1 - 1) * ((k + 1) * D)) := by
        rw [Nat.add_sub_cancel]
        ring

/-- Choose the box radius once, independently of the two dimensions. -/
theorem exists_box_cutoff (n C D : ℕ) (hn : 0 < n) (hc : 0 < C) (hd : 0 < D) :
    ∃ B : ℕ, 0 < B ∧ ∀ s r : ℕ,
      (2 * (C * B) + 1) ^ n ≤ (2 * n * (C * B) * D + 1) * s →
      s ≤ r →
      r * B + (2 * (2 * C * B) + 1) ^ n ≤ (2 * (2 * C * B + C) + 1) ^ n →
      False := by
  let b := 2 * C * n * 3 ^ (n - 1) * (n * D)
  have hB : 0 < b + C := by omega
  refine ⟨b + C, hB, fun s r h₁ hs h₂ ↦ ?_⟩
  have h : b + C ≤ b := box_cutoff_bound n C D _ s r hn hd hB h₁ hs h₂
  omega

end Schinzel
