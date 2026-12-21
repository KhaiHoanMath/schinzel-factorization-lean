module

public import Schinzel.GridGainUniform

@[expose] public section

/-!
# Uniform scalar bounds over the orders of the covers

The error caused by restricting the minor is determined by the
original grid assignment and by the largest cover order Q. The
radial term is bounded using just the height of G and the degree d.
-/

namespace Schinzel.IndexedDivisor
open Polynomial NumberField Real Finset Grid

variable {K : Type*} [Field K] [NumberField K]
  {F G : Polynomial (K[X])} {H : K[X]} {B L n d q P s Q : ℕ}
  {M C₀ : ℝ} {v : InfinitePlace K} (D : IndexedDivisor F G H B L n d M C₀ v)
  {E Δ τ W R D₀ X : ℝ}

theorem radialMass_bound (hB : 2*L ≤ B) (hpos : 0 < B) (hC : 0 ≤ C₀)
    (hh : (Module.finrank ℚ K : ℝ) * planeCoefficientHeight G ≤ C₀) :
    B * D.radialMass ≤ 4 * d * C₀ := by
  have hB' : 2*(L : ℝ) ≤ B := by exact_mod_cast hB
  have hpos' : (0 : ℝ) < B := Nat.cast_pos.mpr hpos
  have hgap : (0 : ℝ) < B - (L : ℝ) := by linarith
  have hc : (Module.finrank ℚ K : ℝ) * max 0 (planeCoefficientHeight G) ≤ C₀ := by
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
    exact max_le hC hh
  refine (mul_le_mul_of_nonneg_left D.radial hpos'.le).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hgap]
  linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*(B : ℝ)*d),
    mul_le_mul_of_nonneg_right hB' (by positivity : 0 ≤ 2*(d : ℝ)*C₀)]

variable [NeZero B]

theorem missing_bound (hq : q ≤ Q)
    (hmiss : d - s ≤ n*q*(4*(L+q+1)+1) + (d - D.T.card)) :
    ((d - s : ℕ) : ℝ) ≤ n*(Q : ℝ)*(4*(L+Q+1)+1) +
      patchLossConstant C₀ * (1/M) * n * B + 2*L := by
  have hc : D.S.card ≤ n*B := by simpa [ZMod.card] using card_le_univ D.S
  have hu := hmiss.trans ((Nat.add_le_add_left D.missed _).trans
    (Nat.add_le_add_right (show n*q*(4*(L+q+1)+1) ≤ n*Q*(4*(L+Q+1)+1) by gcongr) _))
  have ht := Nat.cast_le (α := ℝ) |>.mpr hu
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hc] at ht
  push_cast at ht
  linarith only [ht, D.count]

variable [NeZero n] [NeZero q]

/-- A bound uniform in q and the minor. X bounds the initial omissions,
R includes the columns removed during the Laurent approximation. -/
theorem scalar_bounds_of_minor (hB : 4 ≤ B) (hq : q ≤ Q) (hQ : Q ≤ B)
    (hd : d ≤ n*B) (hi : s ≤ d) (hP : 2*P*Q ≤ B)
    (hgap : 2*L ≤ B) (hC : 0 ≤ C₀)
    (hh : (Module.finrank ℚ K : ℝ) * planeCoefficientHeight G ≤ C₀)
    (hmiss : d - s ≤ n*q*(4*(L+q+1)+1) + (d - D.T.card))
    (hX : n*(Q : ℝ)*(4*(L+Q+1)+1) + patchLossConstant C₀ * (1/M) * n * B + 2*L ≤ X)
    (hτ : 0 < τ) (ht : log ((n : ℝ)*B) ≤ τ)
    (hW : (Module.finrank ℚ K : ℝ) *
      (d * log ((n : ℝ)*B) - discriminantHeight H + 2*d*planeCoefficientHeight G) +
      2 * X * log d + 2 * d * log 4 ≤ W)
    (hr : 0 ≤ R) (hR : W ≤ 2 * (R - X) * τ)
    (hE : 720 * (R + 3 * (2*(n : ℝ)*Q*P + R)) ≤ E)
    (hsize : (d : ℝ) + 2*n*Q*P ≤ D₀)
    (hl : W + d * log 9 + 4 * d * C₀ +
      (2*(2*(n : ℝ)*Q*P) + R) * log (2*(n : ℝ)*B) ≤ D₀)
    (hs : 4*d*C₀ ≤ D₀) (hΔ : samplingFactor * D₀ ≤ Δ) :
    D.ScalarBounds s q P τ
      (d * log (↑(n*B : ℕ) : ℝ) - (Module.finrank ℚ K : ℝ) *
        (d * log (↑(n*B : ℕ) : ℝ) - discriminantHeight H + 2*d*planeCoefficientHeight G) -
        2 * ((d - s : ℕ) : ℝ) * log d) E Δ := by
  have h₁ := (D.missing_bound hq hmiss).trans hX
  have h₂ := D.radialMass_bound hgap (NeZero.pos B) hC hh
  have h₃ : 2*(n : ℝ)*q*P ≤ 2*n*Q*P := by gcongr
  have h₄ : 0 ≤ log (2*(n : ℝ)*B) := log_nonneg (by exact_mod_cast NeZero.pos (2*n*B))
  rw [Nat.cast_mul]
  refine D.scalar_bounds hB (hq.trans hQ) hd hi
    ((Nat.mul_le_mul_left _ hq).trans hP) hτ ht (W := W) ?_ hr ?_ ?_ ?_ ?_ (h₂.trans hs) hΔ
  · linarith only [hW, mul_le_mul_of_nonneg_right h₁ (log_natCast_nonneg d)]
  · rw [Nat.cast_sub hi] at h₁
    exact hR.trans (by gcongr)
  · linarith only [hE, h₃]
  · linarith only [hsize, h₃]
  · linarith only [hl, h₂, mul_le_mul_of_nonneg_right h₃ h₄]

end Schinzel.IndexedDivisor
