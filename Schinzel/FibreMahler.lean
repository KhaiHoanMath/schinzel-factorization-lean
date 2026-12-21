module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# The absolute logarithms of roots

For a complex polynomial with nonzero constant term, Mahler's formula
and the product of the roots give an exact identity for the sum of
absolute logarithms. It counts roots with their multiplicities, and
applies also when the polynomial is a nonzero constant.
-/

namespace Schinzel
open Polynomial Real

private theorem sum_abs_log_aux (s : Multiset ℂ) (hs : s.prod ≠ 0) :
    (s.map fun z => |log ‖z‖|).sum =
      2 * (s.map fun z => posLog ‖z‖).sum - log ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.prod_cons] at hs
    obtain ⟨hz, hp⟩ := mul_ne_zero_iff.mp hs
    have ha : |log ‖z‖| = 2 * posLog ‖z‖ - log ‖z‖ := by
      change |log ‖z‖| = 2 * max 0 (log ‖z‖) - log ‖z‖
      rcases le_total 0 (log ‖z‖) with h | h
      · rw [abs_of_nonneg h, max_eq_right h]; ring
      · rw [abs_of_nonpos h, max_eq_left h]; ring
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.prod_cons, norm_mul, log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hp),
      ha, ih hp]
    ring

theorem sum_abs_log_roots {f : ℂ[X]} (h₀ : f.coeff 0 ≠ 0) :
    (f.roots.map fun z => |log ‖z‖|).sum =
      2 * f.logMahlerMeasure - log ‖f.leadingCoeff‖ - log ‖f.coeff 0‖ := by
  have hp : f ≠ 0 := by rintro rfl; simp at h₀
  have h := (IsAlgClosed.splits f).coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hprod := right_ne_zero_of_mul (h.symm.trans_ne h₀)
  rw [sum_abs_log_aux _ hprod, logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, h,
    norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    log_mul (norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hp)) (norm_ne_zero_iff.mpr hprod)]
  ring

theorem sum_abs_log_roots_le {f : ℂ[X]} (h₀ : f.coeff 0 ≠ 0) {A : ℝ}
    (ha : (∑ i ∈ f.support, ‖f.coeff i‖) ≤ exp A) :
    (f.roots.map fun z => |log ‖z‖|).sum ≤
      2 * A - log ‖f.leadingCoeff‖ - log ‖f.coeff 0‖ := by
  have hp : f ≠ 0 := by rintro rfl; simp at h₀
  have hm : f.mahlerMeasure ≤ exp A := (mahlerMeasure_le_sum_norm_coeff f).trans ha
  have hl := (log_le_iff_le_exp (mahlerMeasure_pos_of_ne_zero hp)).mpr hm
  rw [sum_abs_log_roots h₀, logMahlerMeasure_eq_log_MahlerMeasure]
  linarith only [hl]

/-- A polynomial can have a factor X^j. Its zero roots contribute zero
to the sum, and one uses the first nonzero coefficient in place of
the constant term. -/
theorem sum_abs_log_roots_of_first {f : ℂ[X]} {j : ℕ}
    (hj : f.coeff j ≠ 0) (hj' : ∀ i < j, f.coeff i = 0) :
    (f.roots.map fun z => |log ‖z‖|).sum =
      2 * f.logMahlerMeasure - log ‖f.leadingCoeff‖ - log ‖f.coeff j‖ := by
  obtain ⟨g, rfl⟩ := X_pow_dvd_iff.mpr hj'
  have hg : (X ^ j * g).coeff j = g.coeff 0 := by simpa using coeff_X_pow_mul g j 0
  have hg₀ := hg.symm.trans_ne hj
  have h : X ^ j * g ≠ 0 := by intro h; simp [h] at hj
  have hx : logMahlerMeasure (X ^ j) = 0 := by
    simpa [← C_mul_X_pow_eq_monomial] using logMahlerMeasure_monomial j 1
  rw [roots_mul h, roots_X_pow, Multiset.map_add, Multiset.sum_add, sum_abs_log_roots hg₀,
    logMahlerMeasure_mul_eq_add_logMahlerMeasure h, hx, leadingCoeff_mul, leadingCoeff_X_pow, hg]
  simp [Multiset.nsmul_singleton]

end Schinzel
