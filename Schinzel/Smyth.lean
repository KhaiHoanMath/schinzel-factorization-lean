module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

/-!
# A uniform Mahler gap for nonreciprocal units

For an integer polynomial P monic with unit constant term, write
Q = P(0) P.reverse. Both have the same modulus on the circle. If
P − Q = X^k D with D(0) nonzero then (P + Q)^2 + D^2 has constant
term at least five, while its modulus on the circle is at most
4 |P|^2 by the parallelogram law. Jensen's formula gives M(P)^2 ≥ 5/4.

This weaker form of Smyth's bound suffices for prime divisibility.
-/

noncomputable section
namespace Schinzel
open Polynomial
open scoped ComplexConjugate

open Filter MeasureTheory Set Real in
/-- Pointwise domination in modulus on the unit circle implies
domination of Mahler measures, allowing zeros on the circle. -/
theorem mahler_le_of_circle {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ ‖q.eval z‖) :
    p.mahlerMeasure ≤ q.mahlerMeasure := by
  rw [mahlerMeasure_def_of_ne_zero hp, mahlerMeasure_def_of_ne_zero hq]
  gcongr
  apply intervalIntegral.integral_mono_ae_restrict (by positivity)
    p.intervalIntegrable_mahlerMeasure q.intervalIntegrable_mahlerMeasure
  rw [EventuallyLE, eventually_iff_exists_mem]
  use {x : ℝ | eval (circleMap 0 1 x) p ≠ 0}
  simp only [mem_ofPred]
  constructor
  · rw [mem_ae_iff, compl_def, Measure.restrict_apply' (by simp)]
    apply (Finite.of_sdiff _ <| finite_singleton (2 * π)).measure_zero
    simp only [ne_eq, mem_ofPred_eq, Decidable.not_not, inter_sdiff_assoc, Icc_sdiff_right]
    rw [ofPred_inter_eq_sep]
    apply Finite.of_finite_image (f := circleMap 0 1)
    · apply (Multiset.finite_toSet p.roots).subset
      simp [hp]
    · exact fun _ h _ k l =>
        injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith) h.1 k.1 l
  · intro x hx
    exact Real.log_le_log (norm_pos_iff.mpr hx) (h _ (by simp))

/-- Reversal preserves the modulus of an integer polynomial on the unit circle. -/
theorem norm_reverse_on_circle (P : ℤ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(P.reverse.map (algebraMap ℤ ℂ)).eval z‖ = ‖(P.map (algebraMap ℤ ℂ)).eval z‖ := by
  let ι := algebraMap ℤ ℂ
  let _ : Invertible z := invertibleOfNonzero (norm_ne_zero_iff.mp (by rw [hz]; norm_num))
  have he := eval₂_reverse_mul_pow ι z P
  have ht : ((P.reverse.map ι).map (starRingEnd ℂ)) = P.reverse.map ι := by
    rw [map_map, show (starRingEnd ℂ).comp ι = ι from Subsingleton.elim _ _]
  rw [invOf_eq_inv, Complex.inv_eq_conj hz, ← eval_map, ← eval_map,
    ← ht, eval_map_apply] at he
  have h := congrArg norm he
  rw [norm_mul, Complex.norm_conj, norm_pow, hz, one_pow, mul_one] at h
  exact h

private theorem auxiliary_on_circle {P Q D : ℂ[X]} {k : ℕ}
    (hd : P - Q = X ^ k * D) {z : ℂ} (hz : ‖z‖ = 1)
    (he : ‖Q.eval z‖ = ‖P.eval z‖) :
    ‖((P + Q)^2 + D^2).eval z‖ ≤ ‖(C 4 * P^2).eval z‖ := by
  have h := congrArg (fun R : ℂ[X] => ‖R.eval z‖) hd
  simp only [eval_sub, eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hz,
    one_pow, one_mul] at h
  rw [eval_add, eval_pow, eval_pow, eval_add, eval_mul, eval_pow, eval_C]
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow, norm_pow, ← h, parallelogram_law_with_norm ℂ, norm_mul, norm_pow, he]
  norm_num
  linarith

private theorem auxiliary_constant (P Q D : ℤ[X]) (hc : IsUnit (P.coeff 0))
    (hQ : Q.coeff 0 = P.coeff 0) (hD : D.coeff 0 ≠ 0) :
    5 ≤ ‖(((P.map (algebraMap ℤ ℂ) + Q.map (algebraMap ℤ ℂ))^2 +
      (D.map (algebraMap ℤ ℂ))^2).coeff 0)‖ := by
  have hu : 5 ≤ ((P.coeff 0 + Q.coeff 0)^2 + D.coeff 0 ^ 2 : ℤ) := by
    have hd := (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hD)
    rw [hQ]
    rcases Int.isUnit_iff.mp hc with h|h <;> rw [h] <;> linarith
  rw [← Polynomial.map_pow, ← Polynomial.map_add, ← Polynomial.map_pow,
    ← Polynomial.map_add, coeff_map, coeff_zero_eq_eval_zero, eval_add, eval_pow,
    eval_pow, eval_add, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero]
  rw [algebraMap_int_eq, eq_intCast, Complex.norm_intCast]
  exact_mod_cast hu.trans (le_abs_self _)

/-- A weak form of Smyth's inequality. No irreducibility assumption
on the polynomial is needed. -/
theorem mahler_nonreciprocal (P : ℤ[X]) (hm : P.Monic) (hc : IsUnit (P.coeff 0))
    (hne : ¬ Associated P P.reverse) :
    5 / 4 ≤ (P.map (algebraMap ℤ ℂ)).mahlerMeasure ^ 2 := by
  let Q := P.reverse * C (P.coeff 0)
  have hQ : Q.coeff 0 = P.coeff 0 := by simp [Q, hm.leadingCoeff]
  have hp : P - Q ≠ 0 := by
    intro he
    apply hne
    conv_lhs => rw [sub_eq_zero.mp he]
    exact (associated_mul_unit_right P.reverse _ (isUnit_C.mpr hc)).symm
  let k := (P - Q).natTrailingDegree
  have hd : X ^ k ∣ P - Q := X_pow_dvd_iff.mpr fun _ hi =>
    coeff_eq_zero_of_lt_natTrailingDegree hi
  obtain ⟨D, hD⟩ := hd
  have hd0 : D.coeff 0 ≠ 0 := by
    rw [← coeff_X_pow_mul D k 0, zero_add, ← hD]
    exact coeff_natTrailingDegree_ne_zero.mpr hp
  let ι := algebraMap ℤ ℂ
  let T := (P.map ι + Q.map ι)^2 + (D.map ι)^2
  have hl : 5 ≤ ‖T.coeff 0‖ := auxiliary_constant P Q D hc hQ hd0
  have ht : T ≠ 0 := by intro h; norm_num [h] at hl
  have hsmall : 5 ≤ T.mahlerMeasure := hl.trans (by
    simpa using norm_coeff_le_choose_mul_mahlerMeasure 0 T)
  have hbig : T.mahlerMeasure ≤ (C 4 * (P.map ι)^2).mahlerMeasure := by
    have hu : P.map ι ≠ 0 := (hm.map ι).ne_zero
    apply mahler_le_of_circle ht (by simp [hu])
    intro z hz
    refine auxiliary_on_circle (k := k) ?_ hz ?_
    · rw [← Polynomial.map_sub, hD, Polynomial.map_mul, Polynomial.map_pow, map_X]
    · unfold Q
      rw [Polynomial.map_mul, eval_mul, norm_mul,
        norm_reverse_on_circle P hz, map_C, eval_C]
      rcases Int.isUnit_iff.mp hc with he|he <;> simp [he, ι]
  rw [mahlerMeasure_mul, mahlerMeasure_const, sq, mahlerMeasure_mul] at hbig
  norm_num at hbig
  change 5 / 4 ≤ (P.map ι).mahlerMeasure ^ 2
  nlinarith

end Schinzel
