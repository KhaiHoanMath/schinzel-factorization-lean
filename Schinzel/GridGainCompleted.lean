module

public import Schinzel.GridGainPerturbation
public import Schinzel.EvaluationSheetEstimate

@[expose] public section

/-!
# The completed determinant controls the sheet gain

Index the completed sheets by an arbitrary finite set σ and transfer
their energies to the pairs in Fin n × ZMod q. Only the performance
of the perturbation on each sheet enters the error term.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Real Matrix

variable {B n q m : ℕ} [NeZero B] [NeZero q] [NeZero m]
  {ι σ : Type*} [Fintype ι] [Fintype σ] {s : ι → σ} {p : ι → ℂ}

/-- Positive moments of the reflected points before moving them
to the grid. -/
def foldedMoment (C : SheetCompletion m s p) (e : Fin n × ZMod q ≃ σ)
    (i : Fin n) (r : ZMod q) (j : ℕ) : ℂ :=
  ∑ k, fold (C.points (e (i,r)) k) ^ j

/-- The explicit upper bound for the positive-frequency energy from
the determinant L and the sum of the positive radial logarithms R. -/
def completedCost (n q m : ℕ) (M L R : ℝ) : ℝ :=
  exp 6 * ((n : ℝ) * q * m * log M - L +
    n * (q : ℝ) * (m * log 2 + (m : ℝ)^2 / M) + 2 * m * R)

omit [NeZero B] in
theorem foldedMoment_energy (C : SheetCompletion m s p) (e : Fin n × ZMod q ≃ σ)
    (hq : q ≤ B) {L : ℝ} (hdet : L ≤ ∑ t, 2 * log ‖(vandermonde (C.points t)).det‖) :
    (∑ i, ∑ r, ∑ j ∈ Icc 1 (2*B/q), ‖foldedMoment C e i r j‖^2 / j) ≤
      completedCost n q m ((B : ℝ)/q) L (∑ i, log (scale (p i))) := by
  have hqp := NeZero.pos q
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hqp
  have hM := (one_le_div hqr).mpr (Nat.cast_le.mpr hq)
  have hJ : ((2*B/q : ℕ) : ℝ) ≤ 3 * ((B : ℝ) / q) := by
    rw [← mul_div_assoc, le_div_iff₀ hqr]
    exact_mod_cast (Nat.div_mul_le_self (2*B) q).trans
      (Nat.mul_le_mul_right B (by decide : 2 ≤ 3))
  have h := C.energy hM hJ hdet
  have he := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at he
  rw [← e.sum_comp, Fintype.sum_prod_type, ← he, Nat.cast_mul,
    exp_neg, ← div_eq_inv_mul, div_le_iff₀ (exp_pos _), mul_comm _ (exp 6)] at h
  exact h

theorem sheetGain_completed (C : SheetCompletion m s p) (e : Fin n × ZMod q ≃ σ)
    (hq : q ≤ B) {L : ℝ} (hdet : L ≤ ∑ t, 2 * log ‖(vandermonde (C.points t)).det‖)
    (z : Fin n → ZMod q → ZMod B → ℂ) (y : Fin n → ZMod q → ℕ → ℂ)
    (E : Fin n → ZMod q → ℝ) (hz : ∀ i r, MatchesPositive q (z i r) (y i r))
    (he : ∀ i r, 0 ≤ E i r)
    (hd : ∀ i r, ∀ a : ℕ → ℂ,
      ‖∑ j ∈ Icc 1 (2*B/q), a j * (y i r j - foldedMoment C e i r j)‖^2 ≤
        E i r * ∑ j ∈ Icc 1 (2*B/q), (j : ℝ) * ‖a j‖^2) :
    sheetGain z ≤ 4 * (completedCost n q m ((B : ℝ)/q) L (∑ i, log (scale (p i))) +
      ∑ i, ∑ r, E i r) := by
  refine (sheetGain_perturbed z _ y E hz he hd).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (foldedMoment_energy C e hq hdet) le_rfl)
    (by norm_num)

end Schinzel.Grid
