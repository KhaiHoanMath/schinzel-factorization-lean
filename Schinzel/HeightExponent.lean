module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Exponents in the height estimate

Only integer powers are needed to compare the lower and upper bounds.
Rounding the degree up to a perfect power costs a constant independent
of the degree.
-/

namespace Schinzel

/-- Compare a fixed exponential upper bound with the lower bound at
an arbitrary integer power. -/
theorem height_exponent (B : ℝ) (hb : 1 ≤ B) :
    ∃ C : ℕ, 0 < C ∧ ∀ (H : ℝ) (g d x : ℕ), 1 ≤ H → 2 ≤ H ^ x →
      H ^ g ≤ B ^ d → g ≤ C * d * x := by
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  have hpos : 0 < C := Nat.pos_of_ne_zero fun he => by
    rw [he, pow_zero] at hC
    exact hC.not_ge hb
  refine ⟨C, hpos, ?_⟩
  intro H g d x hH hx hg
  have h₁ : 1 < H := hH.lt_of_ne fun he => by
    rw [← he, one_pow] at hx
    norm_num at hx
  apply (pow_right_strictMono₀ h₁).le_iff_le.mp
  calc
    H ^ g ≤ B ^ d := hg
    _ ≤ ((2 : ℝ) ^ C) ^ d := pow_le_pow_left₀ (zero_le_one.trans hb) hC.le d
    _ = (2 : ℝ) ^ (C * d) := (pow_mul _ _ _).symm
    _ ≤ (H ^ (x)) ^ (C * d) := pow_le_pow_left₀ (by norm_num) hx _
    _ = H ^ (C * d * x) := by rw [← pow_mul, Nat.mul_comm x]

/-- Use the first admissible integer above the kth root of d. If it
exceeds both X and two, its predecessor is at least half as large. -/
theorem round_exponent (k X : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∃ x : ℕ, X ≤ x ∧ d ≤ x ^ k ∧ x ^ k ≤ C * d := by
  let M := max X 2
  have hM : 2 ≤ M := le_max_right _ _
  refine ⟨M ^ k, Nat.pow_pos (by omega), ?_⟩
  intro d hd
  have hex : ∃ y : ℕ, X ≤ y ∧ d ≤ y ^ k :=
    ⟨max X d, le_max_left _ _, (le_max_right _ _).trans (Nat.le_self_pow hk.ne' _)⟩
  let x := Nat.find hex
  obtain ⟨hX,hx⟩ := Nat.find_spec hex
  refine ⟨x,hX,hx,?_⟩
  by_cases hm : x ≤ M
  · exact (Nat.pow_le_pow_left hm k).trans (Nat.le_mul_of_pos_right _ hd)
  have hX' : X ≤ M := le_max_left _ _
  have hmin : (x - 1) ^ k < d := by
    apply lt_of_not_ge
    intro he
    exact Nat.find_min hex (show x - 1 < x by omega) ⟨by omega,he⟩
  calc
    x ^ k ≤ (2 * (x - 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    _ = 2 ^ k * (x - 1) ^ k := mul_pow ..
    _ ≤ M ^ k * d := Nat.mul_le_mul (Nat.pow_le_pow_left hM _) hmin.le

end Schinzel
