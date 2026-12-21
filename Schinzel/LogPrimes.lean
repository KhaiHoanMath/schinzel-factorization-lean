module

public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-!
# A quadratic supply of primes with a logarithmic cutoff

Write L for the integer part of the base-two logarithm of m. Since
the cutoff N = 2²⁰ m² L is at most m⁴, its natural logarithm is at
most 8 L log 2. Chebyshev's estimate gives more than 1025 m² primes
up to N, leaving more than 1024 m² after the integers below m are
discarded.
-/

namespace Schinzel

private theorem log_prime_count (m : ℕ) (hm : 2 ^ 20 ≤ m) :
    1025 * m ^ 2 < (Nat.primesLE (2 ^ 20 * m ^ 2 * Nat.log 2 m)).card := by
  let L := Nat.log 2 m
  let N := 2 ^ 20 * m ^ 2 * L
  have hm₂ : 2 ≤ m := (by norm_num : 2 ≤ 2 ^ 20).trans hm
  have hm₀ : 0 < m := by omega
  have hL : 0 < L := Nat.log_pos (by decide) hm₂
  have hN : 4 ≤ N := by
    have h : 1 ≤ m ^ 2 * L := Nat.mul_pos (by positivity) hL
    unfold N
    rw [Nat.mul_assoc]
    exact (by norm_num : 4 ≤ 2 ^ 20).trans (Nat.le_mul_of_pos_right _ h)
  have hpow : m ≤ 2 ^ (2 * L) := by
    have h : m < 2 ^ (L + 1) := Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _)
    exact h.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hbound : N ≤ 2 ^ (8 * L) := by
    calc
      N ≤ m * m ^ 2 * m :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (Nat.log_le_self _ _)
      _ = m ^ 4 := by ring
      _ ≤ (2 ^ (2 * L)) ^ 4 := Nat.pow_le_pow_left hpow _
      _ = _ := by rw [← pow_mul, show 2 * L * 4 = 8 * L by omega]
  have hlog : Real.log N ≤ ((8 * L : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
    exact_mod_cast hbound
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Nat.primesLE_card_eq_primeCounting, ← Nat.cast_lt (α := ℝ)]
  refine lt_of_lt_of_le ?_ (Chebyshev.pi_ge_of_four_le hN)
  rw [lt_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog (by positivity)) ?_
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ hlog₂
  rw [← Nat.cast_mul, Nat.cast_lt]
  calc
    1025 * m ^ 2 * (8 * L) = (1025 * 8) * (m ^ 2 * L) := by ring
    _ < 2 ^ 20 * (m ^ 2 * L) := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = N := (Nat.mul_assoc _ _ _).symm

/-- More than 1024 m² primes in the required interval. -/
theorem log_primes (m : ℕ) (hm : 2 ^ 20 ≤ m) :
    ∃ s : Finset ℕ, 1024 * m ^ 2 < s.card ∧
      ∀ p ∈ s, p.Prime ∧ m ≤ p ∧ p ≤ 2 ^ 20 * m ^ 2 * Nat.log 2 m := by
  refine ⟨Nat.primesLE (2 ^ 20 * m ^ 2 * Nat.log 2 m) \ Finset.range m, ?_, ?_⟩
  · apply lt_of_lt_of_le _ (Finset.le_card_sdiff _ _)
    rw [Finset.card_range]
    have h := log_prime_count m hm
    have hsq : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
    omega
  · intro p hp
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_range, not_lt] at hp
    exact ⟨hp.1.2, hp.2, hp.1.1⟩

end Schinzel
