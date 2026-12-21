module

public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

/-!
# Decay of the coefficients of a periodic extension

The derivative sequence lives on the circle, so all endpoint terms
cancel exactly. Only the last derivative needs an a priori estimate.
-/

namespace Schinzel
open Real MeasureTheory

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {f g : C(AddCircle (2*π), ℂ)} {n : ℤ}

private theorem fibre_fourier_interval (f : C(AddCircle (2*π), ℂ)) :
    fourierCoeffOn Real.two_pi_pos (fun x : ℝ => f x) n = fourierCoeff f n := by
  rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, sub_zero]

/-- One integration by parts. -/
theorem fibre_fourier_step (hn : n ≠ 0)
    (hd : ∀ x ∈ Set.Ioo 0 (2*π), HasDerivAt (fun u : ℝ => f u) (g x) x) :
    |(n : ℝ)| * ‖fourierCoeff f n‖ = ‖fourierCoeff g n‖ := by
  have hc : Continuous (fun x : ℝ => g x) := g.continuous.comp (AddCircle.continuous_mk' _)
  have hf : Continuous (fun x : ℝ => f x) := f.continuous.comp (AddCircle.continuous_mk' _)
  have he := fourierCoeffOn_of_hasDerivAt_Ioo Real.two_pi_pos hn hf.continuousOn
    (fun x hx => hd x (by simpa [min_eq_left two_pi_pos.le, max_eq_right two_pi_pos.le] using hx))
    (hc.intervalIntegrable _ _)
  rw [fibre_fourier_interval, fibre_fourier_interval, AddCircle.coe_period,
    QuotientAddGroup.mk_zero, QuotientAddGroup.mk_zero, sub_self, mul_zero, zero_sub, Complex.ofReal_zero,
    sub_zero, Complex.ofReal_mul, Complex.ofReal_ofNat] at he
  rw [he]
  simp only [norm_mul, norm_div, norm_neg, norm_one, Complex.norm_I, mul_one,
    Complex.norm_intCast, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hn' : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hn)
  have hπ := Real.pi_ne_zero
  field_simp

theorem fibre_fourier_bound {B : ℝ} (h : ∀ t, ‖f t‖ ≤ B) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ B := by
  unfold fourierCoeff
  have hb : ∀ᵐ t ∂AddCircle.haarAddCircle, ‖fourier (-n) t • f t‖ ≤ B :=
    Filter.Eventually.of_forall fun t => by simpa [norm_smul] using h t
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const hb

/-- Iteration on a periodic derivative sequence. -/
theorem fibre_fourier_decay {B : ℝ} {s : ℕ} (F : ℕ → C(AddCircle (2*π), ℂ))
    (hd : ∀ j < s, ∀ x ∈ Set.Ioo 0 (2*π), HasDerivAt (fun u : ℝ => F j u) (F (j+1) x) x)
    (hb : ∀ t, ‖F s t‖ ≤ B) (hn : n ≠ 0) :
    |(n : ℝ)|^s * ‖fourierCoeff (F 0) n‖ ≤ B := by
  have h (j : ℕ) (hj : j ≤ s) :
      |(n : ℝ)|^j * ‖fourierCoeff (F 0) n‖ = ‖fourierCoeff (F j) n‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ', mul_assoc, ih (by omega)]
        exact fibre_fourier_step hn (hd j hj)
  rw [h _ le_rfl]
  exact fibre_fourier_bound hb n

end Schinzel
