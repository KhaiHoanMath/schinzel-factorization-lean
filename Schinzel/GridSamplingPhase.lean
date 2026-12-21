module

public import Schinzel.GridSamplingOccupancy
public import Schinzel.GridSamplingFejer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# An explicit bound for the Fejér kernel

The chord controls the geometric series away from its peak. Measuring
angles in turns, an interval of length one can meet at most three
translates of the central half-period.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Real
open scoped ComplexConjugate

def unitTurn (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ))

theorem norm_unitTurn (x : ℝ) : ‖unitTurn x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem unitTurn_add (x y : ℝ) : unitTurn (x + y) = unitTurn x * unitTurn y := by
  unfold unitTurn
  rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem unitTurn_period (x : ℝ) : unitTurn (x + 1) = unitTurn x := by
  rw [unitTurn_add, show unitTurn 1 = 1 from ?_, mul_one]
  unfold unitTurn
  rw [mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm, Complex.exp_two_pi_mul_I]

theorem unitTurn_sub (x y : ℝ) : unitTurn (x - y) = unitTurn x * conj (unitTurn y) := by
  have h := unitTurn_add (x-y) y
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, Complex.mul_conj', norm_unitTurn]
  simp

theorem unitTurn_chord {x : ℝ} (hx : |x| ≤ 1 / 2) :
    4 * |x| ≤ ‖unitTurn x - 1‖ := by
  rw [unitTurn, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), show (2 * π * x / 2) = π * x by ring]
  have ha : |π * x| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hx pi_pos.le]
  have h := Real.mul_abs_le_abs_sin ha
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_pos.ne'] at h
  linarith only [h]

private theorem fejer_short {M : ℝ} {T : ℕ} (hM : 0 < M) (hT : M ≤ T)
    {x y : ℝ} (hd : |y - x| ≤ 1 / 2) :
    fejer T (unitTurn y) (unitTurn x) ≤ (T : ℝ)^2 * binWeight M x y := by
  let w := unitTurn (y - x)
  let D := ∑ a ∈ range T, w ^ a
  let n := ⌊M * |y - x|⌋₊
  have hw : ‖w‖ = 1 := norm_unitTurn _
  have hD : ‖D‖ ≤ T := (norm_sum_le _ _).trans_eq (by simp [norm_pow, hw])
  have hnear : ‖D‖ * ‖w - 1‖ ≤ 2 := by
    rw [← norm_mul, show D = ∑ a ∈ range T, w ^ a from rfl, geom_sum_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_pow, hw, one_pow, norm_one]; norm_num)
  have hch : 4 * |y - x| ≤ ‖w - 1‖ := unitTurn_chord hd
  have hk : ‖D‖ * ((n : ℝ) + 1) ≤ T := by
    by_cases hn : n = 0
    · simpa only [hn, Nat.cast_zero, zero_add, mul_one] using hD
    have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h₂ : (n : ℝ) ≤ M * |y-x| := Nat.floor_le (by positivity)
    have h₃ : (n : ℝ) + 1 ≤ M * ‖w - 1‖ / 2 := by
      linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hch hM.le]
    refine (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hnear hM.le, hT]
  rw [fejer, ← unitTurn_sub, binWeight, ← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hk 2

private theorem fejer_wrap {M : ℝ} {T : ℕ} (hM : 0 < M) (hT : M ≤ T)
    {x y : ℝ} (hd : |y - x| ≤ 1) :
    fejer T (unitTurn y) (unitTurn x) ≤ (T : ℝ)^2 *
      (binWeight M x y + binWeight M (x+1) y + binWeight M (x-1) y) := by
  have h₁ := binWeight_nonneg M x y
  have h₂ := binWeight_nonneg M (x+1) y
  have h₃ := binWeight_nonneg M (x-1) y
  by_cases hc : |y - x| ≤ 1 / 2
  · exact (fejer_short hM hT hc).trans
      (mul_le_mul_of_nonneg_left (by linarith only [h₂, h₃]) (sq_nonneg _))
  rw [abs_le] at hd hc
  by_cases h : x ≤ y
  · have hi : 1 / 2 < y - x := lt_of_not_ge fun he => hc ⟨by linarith, he⟩
    have h' := fejer_short hM hT (show |y - (x+1)| ≤ 1 / 2 from
      abs_le.mpr (by constructor <;> linarith))
    rw [unitTurn_period] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith only [h₁, h₃]) (sq_nonneg _))
  · have hi : y - x < -(1 / 2) := lt_of_not_ge fun he => hc ⟨he, by linarith⟩
    have h' := fejer_short hM hT (show |y - (x-1)| ≤ 1 / 2 from
      abs_le.mpr (by constructor <;> linarith))
    rw [show unitTurn (x-1) = unitTurn x from
      (unitTurn_period (x-1)).symm.trans (by rw [sub_add_cancel])] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂]) (sq_nonneg _))

theorem fejer_row {ι : Type*} {x : ι → ℝ} {s : Finset ι} {M : ℝ} {R T : ℕ}
    (ho : ArcOccupancy s x M R) (hM : 0 < M) (hT : M ≤ T)
    (c : ℝ) (hc : ∀ i ∈ s, |x i - c| ≤ 1) :
    (∑ i ∈ s, fejer T (unitTurn c) (unitTurn (x i))) ≤ (T : ℝ)^2 * (12 * R) := by
  refine (sum_le_sum (s := s) (fun i hi =>
    (fejer_comm ..).le.trans (fejer_wrap hM hT (hc i hi)))).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [ho.sum_binWeight hM c, ho.sum_binWeight hM (c+1), ho.sum_binWeight hM (c-1)]

end Schinzel.Grid
