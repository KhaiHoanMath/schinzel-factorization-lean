module

public import Schinzel.FibreMahlerMean
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# Integrating a selection of roots around a horizontal period

Each selected set consists of distinct roots of the vertical fibre. The
set of selected roots may vary with the angle. Only the number of sets
contributing at a point is bounded.
-/

namespace Schinzel
open Polynomial Real MeasureTheory Filter
open scoped Classical

variable {ι κ : Type*} {f : ℂ[X]} {G : Polynomial (ℂ[X])} {r H U : ℝ} {L D : ℕ}

theorem sum_abs_log_selection (s : Finset ι) (z : ι → ℂ) (hinj : Set.InjOn z s)
    (hf : f ≠ 0) (hz : ∀ i ∈ s, f.eval (z i) = 0) :
    (∑ i ∈ s, |log ‖z i‖|) ≤ (f.roots.map fun x => |log ‖x‖|).sum := by
  have hs : (s.image z).val ≤ f.roots := by
    apply (Multiset.le_iff_subset (s.image z).nodup).mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_roots hf).mpr (hz i hi)
  obtain ⟨t, ht⟩ := exists_add_of_le hs
  rw [ht, Multiset.map_add, Multiset.sum_add, ← Finset.sum_eq_multiset_sum, Finset.sum_image hinj]
  apply le_add_of_nonneg_right
  apply Multiset.sum_nonneg
  intro a ha
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp ha
  exact abs_nonneg _

theorem sum_abs_log_selections (T : Finset κ) (s : κ → Finset ι) (z : κ → ι → ℂ)
    (hD : T.card ≤ D) (hf : f ≠ 0)
    (hinj : ∀ i ∈ T, Set.InjOn (z i) (s i))
    (hz : ∀ i ∈ T, ∀ j ∈ s i, f.eval (z i j) = 0) :
    (∑ i ∈ T, ∑ j ∈ s i, |log ‖z i j‖|) ≤
      D * (f.roots.map fun x => |log ‖x‖|).sum := by
  have h := Finset.sum_le_sum fun i hi =>
    sum_abs_log_selection (s i) (z i) (hinj i hi) hf (hz i hi)
  rw [Finset.sum_const, nsmul_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) ?_)
  apply Multiset.sum_nonneg
  intro a ha
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp ha
  exact abs_nonneg _

theorem polynomial_circle_ae_ne_zero {P : ℂ[X]} (hp : P ≠ 0) (hr : r ≠ 0) :
    ∀ᵐ t : ℝ, P.eval (circleMap 0 r t) ≠ 0 := by
  have h : ∀ᶠ x in codiscrete ℂ, P.eval x ≠ 0 := eventually_eval_ne_zero_codiscrete hp
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
  apply ae_restrict_le_codiscreteWithin MeasurableSet.univ
  exact circleMap_preimage_codiscrete (c := 0) hr
    (codiscreteWithin_mono (Set.subset_univ _) h)

/-- A period may start at any real angle. W is the total contribution
of all selections covering that angle. -/
theorem fibre_period_bound (a : ℝ) (W : ℝ → ℝ)
    (hg : G ≠ 0) (hL : ∀ i, (G.coeff i).natDegree ≤ L)
    (hn : (∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, ‖(G.coeff i).coeff j‖) ≤ 1)
    (hc : ∀ i j, (G.coeff i).coeff j ≠ 0 → exp (-H) ≤ ‖(G.coeff i).coeff j‖)
    (hu : 0 ≤ U) (hr : exp (-U) ≤ r) (hr' : r ≤ exp U)
    (hw : IntervalIntegrable W volume a (a + 2 * π))
    (h : ∀ t, let f := G.map (evalRingHom (circleMap 0 r t))
              f ≠ 0 → W t ≤ D * (f.roots.map fun z => |log ‖z‖|).sum) :
    (∫ t in a..a + 2 * π, W t) ≤ D * (2 * π * (4 * (L * U) + 2 * H)) := by
  let V := fun t => fibreLogBound G L U (circleMap 0 r t)
  have hper : Function.Periodic V (2 * π) := fun t => by simp [V, periodic_circleMap 0 r t]
  have hint := hper.intervalIntegrable₀ two_pi_pos.ne' (circleIntegrable_fibreLogBound G L U r)
    a (a + 2 * π)
  have hr₀ := (exp_pos _).trans_le hr
  have hle : W ≤ᵐ[volume] fun t => D * V t := by
    filter_upwards [polynomial_circle_ae_ne_zero (leadingCoeff_ne_zero.mpr hg) hr₀.ne',
      polynomial_circle_ae_ne_zero (trailingCoeff_ne_zero.mpr hg) hr₀.ne'] with t ht hl
    have hx : ‖circleMap 0 r t‖ ≤ exp U := by rwa [norm_circleMap_zero, abs_of_pos hr₀]
    have hf : G.map (evalRingHom (circleMap 0 r t)) ≠ 0 :=
      leadingCoeff_ne_zero.mp
        ((leadingCoeff_map_of_leadingCoeff_ne_zero _ ht).trans_ne ht)
    exact (h t hf).trans (mul_le_mul_of_nonneg_left (sum_abs_log_fibre hL hn hu hx hl ht)
      (Nat.cast_nonneg _))
  have hi := intervalIntegral.integral_mono_ae (le_add_of_nonneg_right two_pi_pos.le)
    hw (hint.const_mul (D : ℝ)) hle
  rw [intervalIntegral.integral_const_mul, hper.intervalIntegral_add_eq a 0, zero_add] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hmean := circleAverage_fibreLogBound hg hL hc hu hr
  rw [circleAverage_def, smul_eq_mul, inv_mul_le_iff₀ two_pi_pos] at hmean
  exact hmean

end Schinzel
