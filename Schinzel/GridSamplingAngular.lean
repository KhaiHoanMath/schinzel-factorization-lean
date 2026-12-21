module

public import Schinzel.GridSamplingArc

@[expose] public section

/-!
# Angular motion in reciprocal energy

The mean-value inequality on [0,1] and a sampling bound for the
intermediate arguments give the required dual estimate.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Real

variable {ι : Type*} {s : Finset ι} {x y : ι → ℝ} {M : ℝ} {J R : ℕ}

def angularCost (s : Finset ι) (x y : ι → ℝ) (J R : ℕ) (M : ℝ) : ℝ :=
  (∑ i ∈ s, ‖turnVelocity (x i) (y i)‖^2) * (360 * (R : ℝ) * M * J)

theorem angularCost_nonneg (s : Finset ι) (x y : ι → ℝ) (J R : ℕ) (hM : 0 ≤ M) :
    0 ≤ angularCost s x y J R M :=
  mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem arcDeriv_bound {t : ℝ} (ho : ArcOccupancy s (pathTurn x y t) M R)
    (hs : ∀ i ∈ s, ∀ k ∈ s, |pathTurn x y t i - pathTurn x y t k| ≤ 1)
    (hM : 1 ≤ M) (hJ : (J : ℝ) ≤ 3 * M) (a : ℕ → ℂ) :
    ‖arcDeriv s x y J a t‖^2 ≤ angularCost s x y J R M *
      ∑ j ∈ Icc 1 J, (j : ℝ) * ‖a j‖^2 := by
  have hb := sampling_nat ho hs hM hJ (fun j => j * a j)
  have hle : (∑ j ∈ Icc 1 J, ‖(j : ℂ) * a j‖^2) ≤
      (J : ℝ) * ∑ j ∈ Icc 1 J, (j : ℝ) * ‖a j‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [norm_mul, Complex.norm_natCast, mul_pow, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hj).2) (by positivity)
  rw [angularCost, mul_assoc, mul_assoc (360 * (R : ℝ) * M)]
  exact (norm_sum_mul_sq s (fun i => turnVelocity (x i) (y i))
    (fun i => ∑ j ∈ Icc 1 J, j * a j * unitTurn (pathTurn x y t i)^j)).trans
      (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hle (by positivity)))
        (sum_nonneg fun _ _ => sq_nonneg _))

theorem angular_dual (ho : ∀ t ∈ Set.Ico (0 : ℝ) 1, ArcOccupancy s (pathTurn x y t) M R)
    (hs : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ i ∈ s, ∀ k ∈ s,
      |pathTurn x y t i - pathTurn x y t k| ≤ 1)
    (hM : 1 ≤ M) (hJ : (J : ℝ) ≤ 3 * M) (a : ℕ → ℂ) :
    ‖∑ j ∈ Icc 1 J, a j * ∑ i ∈ s, (unitTurn (y i)^j - unitTurn (x i)^j)‖^2 ≤
      angularCost s x y J R M * ∑ j ∈ Icc 1 J, (j : ℝ) * ‖a j‖^2 := by
  have hp := zero_le_one.trans hM
  have hd := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (arcPoly_deriv s x y J a t).hasDerivWithinAt)
    (fun t ht => Real.le_sqrt_of_sq_le (arcDeriv_bound (ho t ht) (hs t ht) hM hJ a))
  rw [arcPoly_endpoints] at hd
  simp_rw [sum_sub_distrib]
  exact (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq
    (Real.sq_sqrt (mul_nonneg (angularCost_nonneg s x y J R hp)
      (sum_nonneg fun _ _ => by positivity)))

end Schinzel.Grid
