module

public import Schinzel.GridGainIndexed

@[expose] public section

/-!
# Explicit scalar bounds for a selected minor

Write R for an upper bound on all missing original columns and let m
be the number of powers on each completed sheet. The number of added
columns is at most n q m - d + R. This bound accounts for both the new
grid nodes and their determinant cost.
-/

namespace Schinzel.IndexedDivisor
open Polynomial NumberField Real Finset Grid Matrix

variable {K : Type*} [Field K] [NumberField K]
  {F G : Polynomial (K[X])} {H : K[X]} {B L n d q P : ℕ}
  {M C₀ : ℝ} {v : InfinitePlace K} (D : IndexedDivisor F G H B L n d M C₀ v)
  {I : Finset (Fin d)} (h : I ⊆ D.T)
  {E Δ L₀ τ : ℝ}

/-- The required size inequalities are independent of the choice of
the retained columns and of the completed sheets. -/
structure ScalarBounds (s q P : ℕ) (τ L₀ E Δ : ℝ) : Prop where
  mesh : 4 ≤ B
  order_le : q ≤ B
  τ_pos : 0 < τ
  log_le : log s ≤ τ
  bounds :
    let m := coverShifts d n L q + 2*P
    (m : ℝ) ≤ 2*((B : ℝ)/q) ∧
    ∃ R D₀ : ℝ,
      s * log s + 2 * s * log 4 - L₀ ≤ 2 * (R - ((d : ℝ) - s)) * τ ∧
      720 * (R + 3 * ((n : ℝ)*q*m - d + R)) ≤ E ∧
      (n : ℝ)*q*m ≤ D₀ ∧
      (n : ℝ)*q*m*log ((B : ℝ)/q) - L₀ +
        2 * d * log 4 + d * log (9 * (n : ℝ) * q) + 2 * P * D.radialMass +
        ((n : ℝ)*q*m - d + R) * log ((n : ℝ)*q*m) ≤ D₀ ∧
      ((B : ℝ)/q)*D.radialMass ≤ D₀ ∧ samplingFactor * D₀ ≤ Δ

variable [NeZero B] [NeZero q] [NeZero n] [NeZero (coverShifts d n L q + 2*P)]

theorem sheet_estimate_of_scalar (U : Finset ↥I)
    (C : SheetCompletion (coverShifts d n L q + 2*P)
      (fun j : ↥U => D.coverSheet h q j) (fun j : ↥U => D.z j.val))
    (hc : 2 * ((I.card - U.card : ℕ) : ℝ) * τ ≤
        I.card * log I.card + 2 * I.card * log 4 - L₀)
    (hdet : L₀ - 2 * I.card * log 4 - U.card * log (9 * (n : ℝ) * q) +
        2 * P * (∑ j : ↥U, log ‖D.z j.val‖) -
        C.gaps * log ((n : ℝ) * q * ↑(coverShifts d n L q + 2*P)) ≤
        ∑ u, 2 * log ‖(vandermonde (C.points u)).det‖)
    (hb : D.ScalarBounds I.card q P τ L₀ E Δ) :
    SheetEstimate D.row d E Δ q := by
  let m := coverShifts d n L q + 2*P
  obtain ⟨hm, R, D₀, hR, hE, hsize, hl, hs, hΔ⟩ := hb.bounds
  have hu : U.card ≤ I.card := by simpa using card_le_univ U
  have hId : (I.card : ℝ) ≤ d := by exact_mod_cast (by simpa using card_le_univ I : I.card ≤ d)
  have hud := (Nat.cast_le.mpr hu).trans hId
  have hmissing : (d : ℝ) - U.card ≤ R := by
    have he := le_of_mul_le_mul_right (hc.trans hR) hb.τ_pos
    rw [Nat.cast_sub hu] at he
    linarith only [he]
  have hcount : (U.card : ℝ) + C.gaps = (n : ℝ)*q*m := by
    have he := C.count
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at he
    exact_mod_cast he
  have hgap : (C.gaps : ℝ) ≤ (n : ℝ)*q*m - d + R := by linarith only [hcount, hmissing]
  refine D.sheet_estimate h U C hb.mesh hb.order_le hm hdet ?_ hsize ?_ hs hΔ
  · linarith only [hE, hgap, hmissing]
  · have hr : -(∑ j : ↥U, log ‖D.z j.val‖) ≤ D.radialMass := by
      rw [← sum_neg_distrib]
      exact le_trans (sum_le_sum fun j _ => neg_le_abs _) (D.retained_radial h U)
    have h₁ : 0 ≤ log (9 * (n : ℝ) * q) := by
      apply log_nonneg
      exact_mod_cast NeZero.pos (9*n*q)
    have h₂ : 0 ≤ log ((n : ℝ)*q*m) := by
      apply log_nonneg
      exact_mod_cast NeZero.pos (n*q*m)
    have h₃ : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
    linarith only [hl, mul_le_mul_of_nonneg_right hgap h₂,
      mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * (P : ℝ)),
      mul_le_mul_of_nonneg_right hud h₁, mul_le_mul_of_nonneg_right hId h₃]

end Schinzel.IndexedDivisor
