module

public import Schinzel.GridGain
public import Schinzel.GridEnergy

@[expose] public section

/-!
# Stability of the total reciprocal energy

The dual estimates can be supplied separately for the individual
sheets. Their costs are added before the factor of four is applied.
The use of powers on the unit circle also covers the residue B/2.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Real
open scoped ComplexConjugate

variable {B n q : ℕ} [NeZero B] [NeZero q]

omit [NeZero q] in
/-- The signed Fourier sum on the unit circle and the corresponding
positive power sum have the same norm. -/
theorem matches_circle_powers {ι : Type*} [Fintype ι] (x : ι → ℂ)
    (hx : ∀ i, ‖x i‖ = 1) :
    MatchesPositive q (fun j : ZMod B => ∑ i, x i ^ j.valMinAbs)
      (fun k : ℕ => ∑ i, x i ^ k) := by
  intro j _ _
  change ‖∑ i, x i ^ j.valMinAbs‖ = ‖∑ i, x i ^ j.valMinAbs.natAbs‖
  rcases j.valMinAbs.natAbs_eq with h | h
  · conv_lhs => rw [h]
    simp_rw [zpow_natCast]
  · conv_lhs => rw [h]
    simp_rw [zpow_neg, zpow_natCast, ← inv_pow, Complex.inv_eq_conj (hx _),
      ← map_pow, ← map_sum]
    rw [Complex.norm_conj]

theorem sheetGain_perturbed (z : Fin n → ZMod q → ZMod B → ℂ)
    (x y : Fin n → ZMod q → ℕ → ℂ) (C : Fin n → ZMod q → ℝ)
    (hz : ∀ i r, MatchesPositive q (z i r) (y i r)) (hc : ∀ i r, 0 ≤ C i r)
    (hd : ∀ i r, ∀ a : ℕ → ℂ,
      ‖∑ j ∈ Icc 1 (2*B/q), a j * (y i r j - x i r j)‖^2 ≤
        C i r * ∑ j ∈ Icc 1 (2*B/q), (j : ℝ) * ‖a j‖^2) :
    sheetGain z ≤ 4 * ((∑ i, ∑ r, ∑ j ∈ Icc 1 (2*B/q), ‖x i r j‖^2 / j) +
      ∑ i, ∑ r, C i r) := by
  refine (sheetGain_positive z y hz).trans ?_
  have hs := Finset.sum_le_sum (s := univ) fun i _ =>
    Finset.sum_le_sum (s := univ) fun r _ =>
      perturbed_energy (x := x i r) (y := y i r) (hc i r) (hd i r)
  simp only [← mul_sum, sum_add_distrib] at hs
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

end Schinzel.Grid
