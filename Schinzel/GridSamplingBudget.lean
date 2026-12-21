module

public import Schinzel.GridSamplingCost
public import Schinzel.GridGainCompleted

@[expose] public section

/-!
# Size of the completed energy and the displacement cost

The common bound D controls the loss in the logarithm of the
determinant, the completed cardinality and the total radial term.
The constants below are independent of the individual sheet sizes.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Real

variable {n q m d : ℕ} {M L D H : ℝ} {ι : Type*} [Fintype ι]

theorem completedCost_bound (hM : 0 < M) (hm : (m : ℝ) ≤ 2*M)
    (hsize : (n : ℝ)*q*m ≤ D) (hl : (n : ℝ)*q*m*log M - L ≤ D)
    (hs : M*H ≤ D) :
    completedCost n q m M L H ≤ 8 * exp 6 * D := by
  have hD : 0 ≤ D := (by positivity : 0 ≤ (n : ℝ)*q*m).trans hsize
  have hs' : H ≤ D / M := (le_div_iff₀ hM).mpr ((mul_comm H M).le.trans hs)
  have hr : (m : ℝ)*H ≤ 2*D := by
    refine (mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right hm (div_nonneg hD hM.le)).trans_eq ?_
    field_simp
  have ht : (m : ℝ)^2 / M ≤ 2*m := by
    rw [div_le_iff₀ hM, sq, mul_right_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
  have hh : (m : ℝ) * log 2 + (m : ℝ)^2 / M ≤ 3*m := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [ht, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]
  rw [completedCost, show 8 * exp 6 * D = exp 6 * (8 * D) by ring]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith only [hsize, hl, hr,
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n : ℝ)*q)]

def samplingFactor : ℝ :=
  4 * (8 * exp 6 + 4 * (360 * 3 * (2 * (2*π)^2 + 1)))

theorem samplingFactor_pos : 0 < samplingFactor := by
  unfold samplingFactor
  positivity

/-- A single scalar bound for the gain after completing the sheets.
Here M is B/q and d is the number of retained original points. -/
theorem sampling_budget (hM : 0 < M) (hm : (m : ℝ) ≤ 2*M)
    (hsize : (n : ℝ)*q*m ≤ D) (hcard : (d : ℝ) ≤ D)
    (hl : (n : ℝ)*q*m*log M - L ≤ D) (hs : M*H ≤ D) :
    4 * (completedCost n q m M L H +
      4 * (360 * (3 : ℝ) * ((d : ℝ) * (2 * (2*π)^2) + M * H))) ≤
        samplingFactor * D := by
  have hc := completedCost_bound hM hm hsize hl hs
  have ha := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * (2*π)^2)
  unfold samplingFactor
  linarith only [hc, ha, hs]

end Schinzel.Grid
