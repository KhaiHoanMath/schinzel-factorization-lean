module

public import Schinzel.GridRound
public import Schinzel.GridMajorCover

@[expose] public section

/-!
# The two frequency estimates from completed sheets

There is no assumption of pointwise approximation at the grid points.
The squared phase error is summed over a whole period, and the remaining
loss is the low-frequency cost of adding and omitting points.
-/

noncomputable section
namespace Schinzel.Grid
open Finset

variable {B n q P Q : ℕ} [NeZero B] [NeZero q]

/-- Total reciprocal energy of the completed sheets. The q cancels
the factor 1/q in the definition of the weight. -/
def sheetGain (z : Fin n → ZMod q → ZMod B → ℂ) : ℝ :=
  (q : ℝ) * ∑ i, ∑ h, weightedMass q (z i h)

/-- The part of the loss coming from changing the point sets. -/
def sheetLoss (I : Fin n → Finset (ZMod B)) (z : Fin n → ZMod q → ZMod B → ℂ) : ℝ :=
  (q : ℝ) * ∑ i, ∑ h, ∑ j ∈ low B q, ‖coeff (gridSheet (I i) h) j - z i h j‖^2

/-- Cost of the finite frequency correction and the change of point sets. -/
def roundError (I : Fin n → Finset (ZMod B)) (z : Fin n → ZMod q → ZMod B → ℂ) (P : ℕ) : ℝ :=
  2*n*q*roundCost B q P + 16*sheetLoss I z

theorem gain_sum (z : Fin n → ZMod q → ZMod B → ℂ) :
    (∑ i, ∑ b, weightedMass q (sheetTransform (z i) b)) = sheetGain z := by
  rw [sheetGain, mul_sum]
  exact sum_congr rfl fun i _ => sheetTransform_energy (z i) univ (invFreq q)

theorem residual_sum (I : Fin n → Finset (ZMod B)) (z : Fin n → ZMod q → ZMod B → ℂ) :
    (∑ i, ∑ b, residual (I i) b (sheetTransform (z i) b)) = sheetLoss I z := by
  rw [sheetLoss, mul_sum]
  exact sum_congr rfl fun i _ => sheetTransform_loss_unweighted (I i) (z i) (low B q)

private theorem sum_round (I : Fin n → Finset (ZMod B)) (z : Fin n → ZMod q → ZMod B → ℂ)
    (P : ℕ) (M C : ℝ) :
    (∑ i, ∑ b, (2*M*roundCost B q P + 16*M*residual (I i) b (sheetTransform (z i) b)
      + 16*C*weightedMass q (sheetTransform (z i) b))) =
      M*roundError I z P + 16*C*sheetGain z := by
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul, ← mul_sum, gain_sum, residual_sum, roundError]
  ring

/-- The estimate in the reciprocal frequency window of the q-th cover. -/
theorem minor_of_sheets (I : Fin n → Finset (ZMod B)) (z : Fin n → ZMod q → ZMod B → ℂ)
    (hQ : 0 < Q) (hP : 2*(3*P)*Q^2 ≤ B) (hp : 0 < P) :
    minor I Q q ≤ ((Q:ℝ)^2/B)*roundError I z P + 32*sheetGain z := by
  rw [minor_eq_window, show (32:ℝ) = 16*2 by norm_num, ← sum_round]
  exact sum_le_sum fun i _ => sum_le_sum fun b _ =>
    minor_round (I i) b (sheetTransform (z i) b) hQ hP hp

/-- The estimate close to rationals with denominator q. The common
zero-frequency value expresses the equality of the completed counts. -/
theorem major_of_sheets (I : Fin n → Finset (ZMod B)) (z : Fin n → ZMod q → ZMod B → ℂ)
    (hQ : q ≤ Q) (hB : 2*Q^3 ≤ B) (hP : 2*(3*P)*Q^2 ≤ B) (hp : 0 < P)
    (hz : ∀ i, ∃ m, ∀ h, z i h 0 = m) :
    nearMass I Q q ≤ roundError I z P + (32*B/Q)*sheetGain z := by
  have ha := sum_round I z P 1 (2*(B:ℝ)/Q)
  simp only [one_mul, mul_one] at ha
  rw [show 32*(B:ℝ)/Q = 16*(2*B/Q) by ring, ← ha]
  refine (nearMass_le_window I q ((NeZero.pos q).trans_le hQ)).trans ?_
  apply sum_le_sum
  intro i _
  obtain ⟨_, hi⟩ := hz i
  exact sum_le_sum fun b _ => major_round (I i) b (sheetTransform (z i) b)
    hQ hB hP hp (sheetTransform_zero hi)

end Schinzel.Grid
