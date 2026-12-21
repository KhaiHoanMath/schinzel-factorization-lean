module

public import Schinzel.GridSampling
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Sampling along radial segments

At each radius apply the trigonometric sampling inequality to the
positive-frequency polynomial. A quadratic bound for the integrals
permits distinct initial radii, charging only the sum of the lengths.
-/

noncomputable section
namespace Schinzel.Grid
open Finset MeasureTheory

variable {ι : Type*} {s : Finset ι} {x : ι → ℝ} {M : ℝ} {J R : ℕ}

theorem sampling_nat (ho : ArcOccupancy s x M R)
    (hs : ∀ i ∈ s, ∀ k ∈ s, |x i - x k| ≤ 1)
    (hM : 1 ≤ M) (hJ : (J : ℝ) ≤ 3 * M) (a : ℕ → ℂ) :
    (∑ i ∈ s, ‖∑ j ∈ Icc 1 J, a j * unitTurn (x i)^j‖^2) ≤
      360 * (R : ℝ) * M * ∑ j ∈ Icc 1 J, ‖a j‖^2 := by
  have hi : (Icc 1 J).image (fun j : ℕ => (j : ℤ)) ⊆ Icc (-(J : ℤ)) J := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨by omega, by exact_mod_cast (mem_Icc.mp hj).2⟩
  have h := sampling ho hs hM hJ hi (fun j => a j.toNat)
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ)) := Nat.cast_injective
  simpa only [sum_image hinj.injOn, Int.toNat_natCast, zpow_natCast] using h

private theorem segment_quadratic (p : ℝ → ℂ) (hp : Continuous p)
    {u A : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hA : 0 ≤ A) :
    2*A*‖∫ t in u..1, p t‖ ≤ A^2 * (1-u) + ∫ t in (0 : ℝ)..1, ‖p t‖^2 := by
  have h₁ : Continuous (fun t => 2*A*‖p t‖) := continuous_const.mul hp.norm
  have h₂ : Continuous (fun t => ‖p t‖^2) := hp.norm.pow 2
  have h₃ : Continuous (fun t => A^2 + ‖p t‖^2) := continuous_const.add h₂
  have hb := intervalIntegral.integral_mono_on (μ := volume) hu' (h₁.intervalIntegrable u 1)
    (h₃.intervalIntegrable u 1) (fun t _ => by
      nlinarith only [sq_nonneg (A - ‖p t‖)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    intervalIntegrable_const (h₂.intervalIntegrable u 1),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (1-u)] at hb
  have hc := intervalIntegral.integral_mono_interval (μ := volume) (f := fun t => ‖p t‖^2) hu hu' le_rfl
    (Filter.Eventually.of_forall fun t => sq_nonneg ‖p t‖) (h₂.intervalIntegrable 0 1)
  exact (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hu')
    (mul_nonneg (by norm_num) hA)).trans (hb.trans (add_le_add le_rfl hc))

theorem segments_quadratic (p : ι → ℝ → ℂ) (hp : ∀ i ∈ s, Continuous (p i))
    {u : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) {A : ℝ} (hA : 0 ≤ A) :
    2*A*‖∑ i ∈ s, ∫ t in u i..1, p i t‖ ≤
      A^2 * (∑ i ∈ s, (1-u i)) + ∫ t in (0 : ℝ)..1, ∑ i ∈ s, ‖p i t‖^2 := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (by norm_num) hA)).trans ?_
  rw [mul_sum, mul_sum, intervalIntegral.integral_finsetSum (f := fun i t => ‖p i t‖^2)
    (fun i hi => ((hp i hi).norm.pow 2).intervalIntegrable 0 1), ← sum_add_distrib]
  exact sum_le_sum fun i hi => segment_quadratic _ (hp i hi) (hu i hi).1 (hu i hi).2 hA

end Schinzel.Grid
