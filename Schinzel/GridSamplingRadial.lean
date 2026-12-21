module

public import Schinzel.GridSamplingPolynomial
public import Schinzel.GridEnergy

@[expose] public section

/-!
# Radial displacement costs the first power of the displacement

Test the difference of the two exponential sums against its complex
conjugate. Integration along each radial segment supplies exactly the
weight 1/j. The segments may have unrelated lengths.
-/

noncomputable section
namespace Schinzel.Grid
open Finset MeasureTheory
open scoped ComplexConjugate

variable {ι : Type*} {s : Finset ι} {x u : ι → ℝ} {M : ℝ} {J R : ℕ}

def radialError (s : Finset ι) (x u : ι → ℝ) (j : ℕ) : ℂ :=
  ∑ i ∈ s, unitTurn (x i)^j * ((1 - u i ^ j : ℝ) : ℂ)

private theorem radial_identity (s : Finset ι) (x u : ι → ℝ) (J : ℕ) :
    (∑ i ∈ s, ∫ t in u i..1, radialPoly J (fun j => conj (radialError s x u j)) (x i) t) =
      ((∑ j ∈ Icc 1 J, ‖radialError s x u j‖^2 / j : ℝ) : ℂ) := by
  simp_rw [radialPoly_integral]
  rw [sum_comm, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, ← radialError, div_mul_eq_mul_div, Complex.conj_mul', Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_pow]

theorem radial_energy (ho : ArcOccupancy s x M R)
    (hs : ∀ i ∈ s, ∀ k ∈ s, |x i - x k| ≤ 1)
    (hM : 1 ≤ M) (hJ : (J : ℝ) ≤ 3 * M) (hR : 0 < R)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    (∑ j ∈ Icc 1 J, ‖radialError s x u j‖^2 / j) ≤
      360 * (R : ℝ) * M * ∑ i ∈ s, (1 - u i) := by
  let A := 360 * (R : ℝ) * M
  let E := ∑ j ∈ Icc 1 J, ‖radialError s x u j‖^2 / j
  let a (j : ℕ) := conj (radialError s x u j)
  have hA : 0 < A := by unfold A; positivity
  have hE : 0 ≤ E := sum_nonneg fun _ _ => by positivity
  have h := segments_quadratic (fun i => radialPoly J a (x i))
    (fun _ _ => continuous_radialPoly ..) hu hA.le
  have hb := radialPoly_integral_bound ho hs hM hJ a
  have hid : ‖∑ i ∈ s, ∫ t in u i..1, radialPoly J a (x i) t‖ = E := by
    unfold a
    rw [radial_identity, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE]
  rw [hid] at h
  refine le_of_mul_le_mul_left ?_ hA
  have hright : (∫ t in (0 : ℝ)..1, ∑ i ∈ s, ‖radialPoly J a (x i) t‖^2) ≤ A * E := by
    simpa only [a, Complex.norm_conj] using hb
  change A * E ≤ A * (A * _)
  linarith only [h, hright]

theorem fold_polar {z : ℂ} {t : ℝ} (h : z = (‖z‖ : ℂ) * unitTurn t) :
    fold z = unitTurn t * (‖fold z‖ : ℂ) := by
  rw [fold, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (scale_pos _),
    Complex.ofReal_div, Complex.ofReal_pow]
  exact (congrArg (fun w => w / (scale z : ℂ)^2) h).trans (by ring)

theorem one_sub_norm_fold {z : ℂ} (hz : z ≠ 0) :
    1 - ‖fold z‖ ≤ |Real.log ‖z‖| := by
  have hp := norm_pos_iff.mpr hz
  rw [fold, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (scale_pos _),
    scale]
  rcases le_total ‖z‖ 1 with h | h
  · rw [max_eq_left h, one_pow, div_one]
    linarith only [Real.log_le_sub_one_of_pos hp, neg_le_abs (Real.log ‖z‖)]
  · rw [max_eq_right h, show ‖z‖ / ‖z‖^2 = ‖z‖⁻¹ by field_simp]
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hl
    linarith only [hl, le_abs_self (Real.log ‖z‖)]

/-- Radial error in the Fourier sums of the folded roots, in the
notation of the logarithmic energy estimate. -/
theorem radial_fold_energy (ho : ArcOccupancy s x M R)
    (hs : ∀ i ∈ s, ∀ k ∈ s, |x i - x k| ≤ 1)
    (hM : 1 ≤ M) (hJ : (J : ℝ) ≤ 3 * M) (hR : 0 < R)
    (z : ι → ℂ) (hz : ∀ i ∈ s, z i ≠ 0)
    (hp : ∀ i ∈ s, z i = (‖z i‖ : ℂ) * unitTurn (x i)) :
    (∑ j ∈ Icc 1 J, ‖(∑ i ∈ s, unitTurn (x i)^j) - ∑ i ∈ s, fold (z i)^j‖^2 / j) ≤
      360 * (R : ℝ) * M * ∑ i ∈ s, |Real.log ‖z i‖| := by
  let u (i : ι) := ‖fold (z i)‖
  have hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1 :=
    fun _ _ => ⟨norm_nonneg _, fold_le_one _⟩
  have he (j : ℕ) : (∑ i ∈ s, unitTurn (x i)^j) - (∑ i ∈ s, fold (z i)^j) =
      radialError s x u j := by
    rw [← sum_sub_distrib, radialError]
    refine sum_congr rfl fun i hi => ?_
    rw [fold_polar (hp i hi), mul_pow, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, mul_sub, mul_one]
  simp_rw [he]
  exact (radial_energy ho hs hM hJ hR hu).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i hi => one_sub_norm_fold (hz i hi)) (by positivity))

end Schinzel.Grid
