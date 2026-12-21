module

public import Schinzel.GridConvolutionKernel

@[expose] public section

/-!
# Mean square error of rounding

The cost depends only on the Fourier coefficients of the phase outside
the central interval. A pointwise approximation at the cut is unnecessary.
-/

noncomputable section
namespace Schinzel.Grid
open Finset

variable {B : ℕ} [NeZero B] {I : Finset (ZMod B)}
  {w u : ZMod B → ℂ} {s : ZMod B}

theorem taper_error_le (P : ℕ) (p : ZMod B → ℂ) (l : ZMod B) :
    ‖p l - taper P p l‖ ≤ ‖p l‖ := by
  have he : p l - taper P p l = p l * ((1 - plateau P l : ℝ) : ℂ) := by
    rw [taper, Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (plateau_le_one P l))]
  exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (plateau_nonneg P l))

/-- Parseval converts the discrepancy of the tapered polynomial into
the tail of the original Fourier series. -/
theorem taper_energy_le (P : ℕ) (p : ZMod B → ℂ) :
    (∑ k, ‖transform univ p k - transform univ (taper P p) k‖ ^ 2) ≤
      (B : ℝ) * ∑ l ∈ (freqBand B P)ᶜ, ‖p l‖ ^ 2 := by
  have he (k : ZMod B) : transform univ p k - transform univ (taper P p) k =
      transform univ (fun l => p l - taper P p l) k := by
    simp only [transform, sub_mul, sum_sub_distrib]
  simp_rw [he]
  rw [parseval]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← sum_add_sum_compl (freqBand B P)]
  have hzero : (∑ l ∈ freqBand B P, ‖p l - taper P p l‖ ^ 2) = 0 := by
    apply sum_eq_zero
    intro l hl
    simp [taper_eq p hl]
  rw [hzero, zero_add]
  exact sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (taper_error_le P p l) 2

theorem transform_taper_amplitude_bound (P : ℕ) {M : ℝ} (h : ∀ k, ‖u k‖ ≤ M)
    (k : ZMod B) : ‖transform univ (taper P (amplitude u)) k‖ ≤ 2 * M :=
  transform_taper_bound P (fun k => by rw [transform_amplitude]; exact h k) k

/-- A correcting phase u with w(k)u(k) = e(sk/B) on I gives an
approximation by a short circular convolution with uniform norm. -/
theorem circular_round_taper_energy (P : ℕ)
    (hw : ∀ k ∈ I, ‖w k‖ = 1) (hu : ∀ k ∈ I, w k * u k = ZMod.stdAddChar (s * k)) :
    (∑ j, ‖coeff I (s + j) - circular (taper P (amplitude u)) (transform I w) j‖ ^ 2) ≤
      (B : ℝ) ^ 2 * ∑ l ∈ (freqBand B P)ᶜ, ‖amplitude u l‖ ^ 2 := by
  rw [circular_round_energy, sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (taper_energy_le P (amplitude u))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun _ _ _ => sq_nonneg _))
  apply le_of_eq
  apply sum_congr rfl
  intro k hk
  rw [transform_amplitude, ← hu k hk, ← mul_sub, norm_mul, hw k hk, one_mul]

end Schinzel.Grid
