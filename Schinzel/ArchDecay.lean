module

public import Schinzel.RamHeightTests

@[expose] public section

/-!
# The total contribution of a long relation

For a row of length l at least (log N)^(q+5), each term in the
estimate for its critical values is O(N / (log N)^5). Thus even
after allowing for the degree loss (log N)^3 and for all rows, the
result is eventually smaller than any fixed positive multiple of N.
-/

noncomputable section
namespace Schinzel.Arch
open Real Filter

private theorem decay_estimate {q : ℕ} {L N l A W C : ℝ}
    (hq : 1 ≤ q) (hN : 0 ≤ N) (hL : 1 ≤ L) (hl : L^(q+5) ≤ l) (hC : 0 ≤ C) :
    A * (N/l) * L + C * (l * (W * (N/l))/L^5 + 4*(W * (N/l))*(2*L)^q) ≤
      (|A| + C * (|W| + 4 * |W| * 2^q)) * (N/L^5) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hl₀ : 0 < l := (pow_pos hL₀ _).trans_le hl
  have hq' : N/l * L^q ≤ N/L^5 := by
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hN
      (by positivity) hl) (by positivity : 0 ≤ L^q)).trans_eq ?_
    rw [pow_add]
    field_simp
  have h₁ : N/l * L ≤ N/L^5 :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by omega : q ≠ 0)) (by positivity)).trans hq'
  rw [add_mul, mul_assoc C, add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC)
  · rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) h₁ (by positivity) (abs_nonneg _)
  · rw [show l * (W * (N/l)) / L^5 = W * (N/L^5) by field_simp]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  · rw [mul_pow, show 4 * (W * (N/l)) * (2^q * L^q) = 4*W*2^q * (N/l * L^q) by ring]
    exact mul_le_mul (by gcongr; exact le_abs_self _) hq' (by positivity) (by positivity)

private theorem decay_eventually {q : ℕ} (hq : 1 ≤ q)
    (m : ℕ) (A W C K : ℝ) (hC : 0 ≤ C) (hK : 2 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ l : ℝ, (log N)^(q+5) ≤ l →
      (m:ℝ) * (A * ((N:ℝ)/l) * log N + C *
        (l * (W * ((N:ℝ)/l))/(log N)^5 + 4*(W * ((N:ℝ)/l))*(2*log N)^q)) *
        (log N)^3 ≤ K*N := by
  let B := |A| + C * (|W| + 4 * |W| * 2^q)
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((m:ℝ)*B))] with N hL hm
  intro l hl
  have hL₀ : 0 < log N := zero_lt_one.trans_le hL
  have h := decay_estimate (A := A) (W := W) hq (Nat.cast_nonneg N) hL hl hC
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg m)) (by positivity : 0 ≤ (log N)^3)).trans ?_
  calc
    _ = ((m:ℝ)*B) / (log N)^2 * N := by unfold B; field_simp
    _ ≤ 1 * (N:ℝ) := mul_le_mul_of_nonneg_right
      ((div_le_one (by positivity)).mpr (hm.trans (le_self_pow₀ hL (by decide))))
      (Nat.cast_nonneg _)
    _ ≤ K*N := mul_le_mul_of_nonneg_right (by linarith only [hK]) (Nat.cast_nonneg _)

theorem eventually_decay (m : ℕ) (A W K : ℝ) (hK : 2 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ l : ℝ, (log N)^(7*(32^18:ℕ)+6) ≤ l →
      (m:ℝ) * (A * ((N:ℝ)/l) * log N + (40+18*(6*(16+Witt.denominatorConstant))) *
        (l * (W * ((N:ℝ)/l))/(log N)^5 + 4*(W * ((N:ℝ)/l))*(2*log N)^(7*(32^18:ℕ)+1))) *
        (log N)^3 ≤ K*N :=
  decay_eventually (q := 7*(32^18:ℕ)+1) (by decide) m A W _ K
    (by linarith only [Witt.one_le_denominatorConstant]) hK

end Schinzel.Arch
