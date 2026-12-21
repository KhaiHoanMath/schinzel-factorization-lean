module

public import Schinzel.GridGainScalar

@[expose] public section

/-!
# Cancellation of the cover degree in the scalar inequalities

The two leading logarithms add to log(n B) + log 9. Only the extra
powers used to absorb the Laurent polynomials and the missing points
are charged at the larger logarithmic scale log(2 n B).
-/

namespace Schinzel.IndexedDivisor
open Polynomial NumberField Real Finset Grid

variable {K : Type*} [Field K] [NumberField K]
  {F G : Polynomial (K[X])} {H : K[X]} {B L n d q P s : ℕ}
  {M C₀ : ℝ} {v : InfinitePlace K} (D : IndexedDivisor F G H B L n d M C₀ v)
  {E Δ L₀ τ W R D₀ : ℝ}
  [NeZero B] [NeZero q] [NeZero n]

omit [NeZero B] in
private theorem cover_size (L : ℕ) (hd : d ≤ n*B) (hP : 2*P*q ≤ B) :
    let m := coverShifts d n L q + 2*P
    (m : ℝ) ≤ 2*((B : ℝ)/q) ∧
    (n : ℝ)*q*m ≤ d + 2*n*q*P ∧ (n : ℝ)*q*m ≤ 2*n*B := by
  intro m
  have h₁ : n*q*coverShifts d n L q ≤ d := by
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.mul_div_le _ _)
  have h₂ : coverShifts d n L q*q ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ (NeZero.pos n)
    rw [mul_comm (coverShifts d n L q), ← mul_assoc]
    exact h₁.trans hd
  have h₃ : m*q ≤ 2*B := by
    unfold m
    rw [add_mul]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos q))]
    exact_mod_cast h₃
  · have he : n*q*m ≤ d + 2*n*q*P := by
      unfold m
      rw [mul_add, show n*q*(2*P) = 2*n*q*P by ring]
      exact Nat.add_le_add_right h₁ _
    exact_mod_cast he
  · have he : n*q*m ≤ 2*n*B := by
      rw [mul_assoc, mul_comm q, mul_comm 2 n, mul_assoc n]
      exact Nat.mul_le_mul_left n h₃
    exact_mod_cast he

private theorem split_log (B n q : ℕ) [NeZero B] [NeZero n] [NeZero q] :
    log ((B : ℝ)/q) + log (9*(n : ℝ)*q) = log ((n : ℝ)*B) + log 9 := by
  have hB := NeZero.pos B
  have hn := NeZero.pos n
  have hq := NeZero.pos q
  rw [← log_mul (by positivity) (by positivity), ← log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

theorem scalar_bounds (hB : 4 ≤ B) (hq : q ≤ B) (hd : d ≤ n*B)
    (hi : s ≤ d) (hP : 2*P*q ≤ B) (hτ : 0 < τ) (ht : log ((n : ℝ)*B) ≤ τ)
    (hW : d * log ((n : ℝ)*B) + 2 * d * log 4 - L₀ ≤ W)
    (hr : 0 ≤ R) (hR : W ≤ 2 * (R - ((d : ℝ) - s)) * τ)
    (hE : 720 * (R + 3 * (2*(n : ℝ)*q*P + R)) ≤ E)
    (hsize : (d : ℝ) + 2*n*q*P ≤ D₀)
    (hl : W + d * log 9 + B * D.radialMass +
      (2*(2*(n : ℝ)*q*P) + R) * log (2*(n : ℝ)*B) ≤ D₀)
    (hs : B*D.radialMass ≤ D₀) (hΔ : samplingFactor * D₀ ≤ Δ) :
    D.ScalarBounds s q P τ L₀ E Δ := by
  let m := coverShifts d n L q + 2*P
  have hq' := NeZero.pos q
  have hB' := NeZero.pos B
  have hn := NeZero.pos n
  have hN : 0 ≤ log ((n : ℝ)*B) := log_nonneg (by exact_mod_cast NeZero.pos (n*B))
  have hi' : (s : ℝ) ≤ d := Nat.cast_le.mpr hi
  have hlog : log s ≤ log ((n : ℝ)*B) := by
    rcases Nat.eq_zero_or_pos s with hz | hz
    · simpa [hz] using hN
    · exact log_le_log (by positivity) (by exact_mod_cast hi.trans hd)
  obtain ⟨hm, hc, hmax⟩ := cover_size L hd hP
  have hrad : 0 ≤ D.radialMass := sum_nonneg fun _ _ => abs_nonneg _
  have hdiv : (B : ℝ)/q ≤ B := div_le_self (by positivity) (by exact_mod_cast hq')
  refine ⟨hB, hq, hτ, hlog.trans ht, hm, R, D₀, ?_, ?_, hc.trans hsize, ?_, ?_, hΔ⟩
  · refine le_trans ?_ (hW.trans hR)
    gcongr
  · linarith only [hc, hE]
  · have hlog₁ : 0 ≤ log ((B : ℝ)/q) :=
      log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast hq))
    have hlog₂ : log ((B : ℝ)/q) ≤ log (2*(n : ℝ)*B) := by
      apply log_le_log (by positivity)
      refine hdiv.trans ?_
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast NeZero.pos (2*n))
    have hlog₃ : 0 ≤ log ((n : ℝ)*q*m) := by
      simpa only [Nat.cast_mul] using log_natCast_nonneg (n*q*m)
    have hlog₄ : log ((n : ℝ)*q*m) ≤ log (2*(n : ℝ)*B) := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, Nat.cast_zero, mul_zero, log_zero]
        exact log_nonneg (by exact_mod_cast NeZero.pos (2*n*B))
      · exact log_le_log (by positivity) hmax
    have hpower : 2*(P : ℝ) ≤ B := by
      exact_mod_cast (show 2*P ≤ B from (Nat.le_mul_of_pos_right _ hq').trans hP)
    have hmain := mul_le_mul_of_nonneg_right hc hlog₁
    have hcost := mul_le_mul_of_nonneg_right
      (show (n : ℝ)*q*m - d + R ≤ 2*n*q*P + R by linarith only [hc]) hlog₃
    have hbal := congrArg ((d : ℝ) * ·) (split_log B n q)
    linarith only [hW, hl, hmain, hcost, hbal, mul_le_mul_of_nonneg_right hpower hrad,
      mul_le_mul_of_nonneg_left hlog₂ (by positivity : 0 ≤ 2*(n : ℝ)*q*P),
      mul_le_mul_of_nonneg_left hlog₄ (by positivity : 0 ≤ 2*(n : ℝ)*q*P + R)]
  · exact (mul_le_mul_of_nonneg_right hdiv hrad).trans hs

end Schinzel.IndexedDivisor
