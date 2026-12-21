module

public import Schinzel.IndexedBudget

@[expose] public section

/-!
# Explicit scales for the plane argument

Using the integer order cutoff Q itself as the base of all powers
avoids rounding the bandwidth. The hypothesis B ≥ L Q¹⁰⁰⁰ leaves
room both for the discarded patches and for the cyclic shifts.
-/

namespace Schinzel
open Real

variable {n B L Q : ℕ}

set_option exponentiation.threshold 1100 in
private theorem plane_band_power (hQ : 240 ≤ Q) (hB : L * Q^1000 ≤ B) :
    2 * (L*Q^300) * Q ≤ B := by
  have hq : 0 < Q := by omega
  calc
    _ ≤ Q * (L*Q^300) * Q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = L * Q^302 := by ring
    _ ≤ L * Q^1000 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by decide))
    _ ≤ _ := hB

private theorem plane_margin_power (hQ : 240 ≤ (Q:ℝ)) :
    240 * (Q:ℝ)^60 * ((L:ℝ)*((Q:ℝ)^40)^4) ≤ ((L * Q^300 : ℕ) : ℝ) := by
  have hq : 1 ≤ (Q:ℝ) := by linarith
  push_cast
  calc
    _ ≤ (Q:ℝ) * Q^60 * ((L:ℝ)*((Q:ℝ)^40)^4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ (by positivity)) (by positivity)
    _ = (L:ℝ)*Q^221 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) (by positivity)

private theorem plane_size_power (hQ : 240 ≤ (Q:ℝ)) (hB : (L:ℝ)*(Q:ℝ)^1000 ≤ B)
    (hm : 12 ≤ (Q:ℝ)^40) :
    8 * ((L*Q^300:ℕ):ℝ) * ((Q:ℝ)^40 + π + 1) ≤ B := by
  have hq : 1 ≤ (Q:ℝ) := by linarith
  push_cast
  calc
    _ ≤ 8 * ((L:ℝ)*Q^300) * (2*(Q:ℝ)^40) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm, pi_lt_four]) (by positivity)
    _ = 16 * ((L:ℝ)*Q^340) := by ring
    _ ≤ (Q:ℝ) * ((L:ℝ)*Q^340) :=
      mul_le_mul_of_nonneg_right (by linarith only [hQ]) (by positivity)
    _ = (L:ℝ)*Q^341 := by ring
    _ ≤ (L:ℝ)*Q^1000 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) (by positivity)
    _ ≤ _ := hB

set_option exponentiation.threshold 1100 in
/-- A uniform choice matching the powers of the order cutoff in §4. -/
theorem PlaneScale.of_powers (hn : 0 < n) (hL : 0 < L)
    (hB : L * Q^1000 ≤ B) (hQ : 240 ≤ Q) (hlog : 16 * log 4 ≤ log Q)
    (hvol : log ((n:ℝ)*B) ≤ (Q:ℝ)^60/2) :
    PlaneScale n B L Q (L*Q^300) ((Q:ℝ)^40) ((Q:ℝ)^60) ((Q:ℝ)^60/2) := by
  have hq : 0 < Q := by omega
  have hq' : 240 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have h₁ : 1 ≤ (Q:ℝ) := by linarith
  have h₂ : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hp : 0 < L*Q^300 := by positivity
  have hpb : L*Q^300 ≤ B :=
    (Nat.mul_le_mul_left L (Nat.pow_le_pow_right hq (by decide))).trans hB
  have hb := hp.trans_le hpb
  have hbr : (L:ℝ)*(Q:ℝ)^1000 ≤ B := by exact_mod_cast hB
  have hm : (Q:ℝ) ≤ (Q:ℝ)^40 := by
    simpa using pow_le_pow_right₀ h₁ (by decide : (1:ℕ) ≤ 40)
  have hma : 4 * (Q:ℝ)^40 ≤ (Q:ℝ)^60 := by
    calc
      _ ≤ (Q:ℝ) * (Q:ℝ)^40 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Q:ℝ)^41 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  have hmin : 12 ≤ (Q:ℝ)^40 := by linarith only [hq', hm]
  refine ⟨hL, ?_, hmin, ?_, hq, ?_, hlog, ?_, hp, plane_band_power hQ hB,
    by linarith only [hmin, hma], ?_, plane_margin_power hq', plane_size_power hq' hbr hmin,
    by positivity, hvol, by linarith only [hmin, hma, pi_lt_four]⟩
  · rw [mul_comm]
    exact (Nat.mul_le_mul_left L ((by omega : 2 ≤ Q).trans
      (Nat.le_self_pow (by decide) Q))).trans hB
  · rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁
      (by decide : 40 * 6 ≤ 1000)) (Nat.cast_nonneg L)).trans hbr
  · calc
      _ ≤ Q * Q^42 := Nat.mul_le_mul_right _ (by omega)
      _ = Q^43 := by ring
      _ ≤ Q^1000 := Nat.pow_le_pow_right hq (by decide)
      _ ≤ _ := (Nat.le_mul_of_pos_left _ hL).trans hB
  · exact hm.trans (le_mul_of_one_le_left (by positivity) h₂)
  · have hl : ((L*Q^300 : ℕ):ℝ) ≤ (n:ℝ)*B := by
      exact_mod_cast hpb.trans (Nat.le_mul_of_pos_left _ hn)
    exact hl.trans ((log_le_iff_le_exp (by positivity)).mp
      (hvol.trans (half_le_self (by positivity))))

end Schinzel
