module

public import Schinzel.FibrePatchPlane

@[expose] public section

/-!
# The two omission bounds in the plane argument

The degree condition gives room for a loss of one power of Q when
comparing nB with the degree of the divisor. The initial omissions
split into the supplementary rows and endpoints, and the pairs
discarded in choosing patches. Each part uses at most half the budget.
-/

namespace Schinzel
open Grid Real

variable {n L B Q d : ℕ} {C₀ : ℝ}

theorem plane_band_omissions (hB : L * Q^1000 ≤ B) (hQ : 240 ≤ Q)
    (hN : (n : ℝ)*B ≤ d*(Q : ℝ)) :
    2*(n : ℝ)*Q*(↑(L*Q^300 : ℕ) : ℝ)*(Q : ℝ)^2 ≤ d := by
  have hq : (240 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hb : (L : ℝ) * (Q : ℝ)^1000 ≤ B := by exact_mod_cast hB
  rw [Nat.cast_mul, Nat.cast_pow]
  refine le_of_mul_le_mul_right (le_trans ?_ hN) (by linarith only [hq])
  calc
    _ = n * ((L : ℝ) * (2 * (Q : ℝ)^304)) := by ring
    _ ≤ n * ((L : ℝ) * ((Q : ℝ) * (Q : ℝ)^304)) := by
      gcongr
      linarith only [hq]
    _ = n * ((L : ℝ) * (Q : ℝ)^305) := by ring
    _ ≤ n * ((L : ℝ) * (Q : ℝ)^1000) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith only [hq]) (by decide))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) * B := by gcongr

private theorem endpoint_budget {m l q b : ℝ} (hm : 1 ≤ m) (hl : 1 ≤ l)
    (hq : 240 ≤ q) (hb : l * q^1000 ≤ b) :
    2 * (m*q*(4*(l+q+1)+1) + 2*l) * q^3 ≤ m*b := by
  have hq₁ : 1 ≤ q := by linarith only [hq]
  have hlq := le_mul_of_one_le_right (by positivity : 0 ≤ l) hq₁
  have hql := le_mul_of_one_le_left (by positivity : 0 ≤ q) hl
  have hc : 4*(l+q+1)+1 ≤ 13*l*q := by linarith only [hlq, hql, hl]
  have he : 2*l ≤ 2*l*(m*q^2) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hq₁))
  calc
    _ ≤ 2 * (m*q*(13*l*q) + 2*l*(m*q^2)) * q^3 := by gcongr
    _ = m * (l * (30 * q^5)) := by ring
    _ ≤ m * (l * (q * q^5)) := by gcongr; linarith only [hq]
    _ = m * (l * q^6) := by ring
    _ ≤ m * (l * q^1000) := by gcongr; decide
    _ ≤ m * b := by gcongr

private theorem patch_budget {q : ℝ} (hq : 240 ≤ q) (hCq : C₀ ≤ q) :
    2 * patchLossConstant C₀ * (1/q^40) * q^3 ≤ 1 := by
  have hp : 0 < q := by linarith only [hq]
  have hc : 2 * patchLossConstant C₀ ≤ q^37 := by
    calc
      _ ≤ 6000 * q := by
        unfold patchLossConstant
        linarith only [pi_lt_four, hq, hCq]
      _ ≤ q^2 * q := by
        apply mul_le_mul_of_nonneg_right _ hp.le
        exact le_trans (by norm_num : (6000 : ℝ) ≤ 240^2)
          (pow_le_pow_left₀ (by norm_num) hq _)
      _ = q^3 := by ring
      _ ≤ q^37 := pow_le_pow_right₀ (by linarith only [hq]) (by decide)
  calc
    _ ≤ q^37 * (1/q^40) * q^3 := by gcongr
    _ = 1 := by field_simp

theorem plane_initial_omissions (hn : 0 < n) (hL : 0 < L)
    (hB : L * Q^1000 ≤ B) (hQ : 240 ≤ Q) (hCq : C₀ ≤ (Q : ℝ))
    (hN : (n : ℝ)*B ≤ d*(Q : ℝ)) :
    (n*(Q : ℝ)*(4*(L+Q+1)+1) + patchLossConstant C₀*(1/(Q : ℝ)^40)*n*B +
      2*L)*(Q : ℝ)^2 ≤ d := by
  have hq : (240 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hb : (L : ℝ) * (Q : ℝ)^1000 ≤ B := by exact_mod_cast hB
  have hm : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have he := endpoint_budget hm hl hq hb
  have hp := mul_le_mul_of_nonneg_right (patch_budget hq hCq)
    (by positivity : (0 : ℝ) ≤ n * (B : ℝ))
  refine le_of_mul_le_mul_right (le_trans ?_ hN) (by linarith only [hq])
  linarith only [he, hp]

end Schinzel
