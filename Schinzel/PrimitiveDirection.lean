module

public import Schinzel.Isogeny

@[expose] public section

/-! # Removing the common power of a prime from a direction -/

namespace Schinzel

variable {n : ℕ} {a : Vec n}

/-- Factor out the largest power of a prime common to all coordinates.
The absolute value of any fixed nonzero coordinate decreases at each step. -/
theorem exists_prime_power_primitive (ha : a ≠ 0) {p : ℕ} (hp : p.Prime) :
    ∃ (k : ℕ) (b : Vec n), a = (p : ℤ) ^ k • b ∧ ∃ i, ¬ (p : ℤ) ∣ b i := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := Function.ne_iff.mp ha
  clear ha
  induction h : (a i).natAbs using Nat.strong_induction_on generalizing a with
  | ind m ih =>
    by_cases hd : ∀ j, (p : ℤ) ∣ a j
    · choose c hc using hd
      have hci : c i ≠ 0 := by
        intro hz
        exact hi ((hc i).trans (by rw [hz, mul_zero]))
      have hlt : (c i).natAbs < m := by
        rw [← h, hc i, Int.natAbs_mul, Int.natAbs_natCast]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr hci)
      obtain ⟨k, b, hb, hj⟩ := ih _ hlt hci rfl
      have he : a = (p : ℤ) • c := funext hc
      refine ⟨k + 1, b, ?_, hj⟩
      rw [he, hb, smul_smul, pow_succ']
    · exact ⟨0, a, by simp, not_forall.mp hd⟩

/-- Every nonzero direction is a positive multiple of a direction that
remains nonzero after reduction modulo the chosen prime. -/
theorem exists_p_primitive (ha : a ≠ 0) {p : ℕ} (hp : p.Prime) :
    ∃ (g : ℕ) (b : Vec n), 0 < g ∧ a = (g : ℤ) • b ∧ ∃ i, ¬ (p : ℤ) ∣ b i := by
  obtain ⟨k, b, hb, hi⟩ := exists_prime_power_primitive ha hp
  exact ⟨p ^ k, b, pow_pos hp.pos _, by rw [Nat.cast_pow, ← hb], hi⟩

end Schinzel
