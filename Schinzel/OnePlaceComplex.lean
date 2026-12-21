module

public import Schinzel.OnePlaceFactor
public import Schinzel.OnePlaceFibres
public import Mathlib.FieldTheory.SplittingField.Construction

@[expose] public section

/-!
# Nonexceptional complex roots in an arbitrary order

Pull an ordered list of complex roots back to a finite splitting field.
This allows the estimate over conjugates to be applied after choosing
the roots and the embedding for the determinant comparison.
-/

noncomputable section
namespace Schinzel
open Polynomial NumberField Real

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {H : K[X]}
  {G : Polynomial (K[X])} {d L B : ℕ}

theorem one_place_reorder {a : K} (ha : a ≠ 0) (y : Fin d → E)
    (hy : Function.Injective y)
    (he : H.map (algebraMap K E) = C (algebraMap K E a) * ∏ i, (X - C (y i)))
    (σ : K →+* ℂ) (φ : E →+* ℂ) (hφ : φ.comp (algebraMap K E) = σ)
    (z : Fin d → ℂ) (hz : Function.Injective z) (hr : ∀ i, H.eval₂ σ (z i) = 0) :
    ∃ u : Fin d → E, Function.Injective u ∧ (∀ i, φ (u i) = z i) ∧
      H.map (algebraMap K E) = C (algebraMap K E a) * ∏ i, (X - C (u i)) := by
  have hex (i : Fin d) : ∃ j, φ (y j) = z i := by
    have h := hr i
    rw [← hφ, eval₂_eq_eval_map, ← Polynomial.map_map, he, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_prod, eval_mul, eval_C, eval_prod] at h
    have hn := (_root_.map_ne_zero φ).mpr ((_root_.map_ne_zero (algebraMap K E)).mpr ha)
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hn)
    rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩
  choose p hp using hex
  have hinj : Function.Injective p := fun i j h =>
    hz ((hp i).symm.trans ((congrArg (fun k => φ (y k)) h).trans (hp j)))
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj)
  refine ⟨y ∘ p, hy.comp hinj, hp, ?_⟩
  rw [he]
  exact congrArg (C (algebraMap K E a) * ·) (e.prod_comp (fun j => X - C (y j))).symm

variable [NumberField K]

/-- For any ordering of the complex roots, one can omit at most L
exceptional indices and bound the sum over all remaining indices.
The field degree is that of K alone. -/
theorem one_place_complex_nonexceptional (hg : G ≠ 0) (hB : L < B)
    (hG : ∀ i, (G.coeff i).natDegree ≤ L) (hdv : H ∣ planeSpecialize B G)
    (hs : H.Separable) (h0 : H.coeff 0 ≠ 0) (hd : H.natDegree = d) (σ : K →+* ℂ)
    (z : Fin d → ℂ) (hz : Function.Injective z) (hr : ∀ i, H.eval₂ σ (z i) = 0) :
    ∃ s : Finset (Fin d), d - s.card ≤ L ∧
      (∀ i, i ∈ s ↔ G.map (eval₂RingHom σ (z i)) ≠ 0) ∧
      (∑ i ∈ s, |log ‖z i‖|) ≤
        2 * (Module.finrank ℚ K : ℝ) * (s.card * (planeCoefficientHeight G / ((B : ℝ) - L))) := by
  subst d
  let F := H.SplittingField
  let _ : NumberField F := NumberField.of_module_finite K F
  let _ : Algebra K ℂ := σ.toAlgebra
  let ι : F →ₐ[K] ℂ := IsAlgClosed.lift
  let φ := ι.toRingHom
  have hφ : φ.comp (algebraMap K F) = σ := RingHom.ext ι.commutes
  obtain ⟨y, hy, _, he⟩ := one_place_roots_of_splits F H hs h0 (SplittingField.splits H)
  have ha : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (fun h => h0 (by rw [h, coeff_zero]))
  obtain ⟨u, hi, hu, he'⟩ := one_place_reorder ha y hy he σ φ hφ z hz hr
  obtain ⟨s, hc, hm, hb⟩ := one_place_nonexceptional hg hB hG hdv ha u hi he'
  refine ⟨s, hc, fun i => ?_, ?_⟩
  · have hmap : φ.comp (aeval (R := K) (u i)).toRingHom = eval₂RingHom σ (z i) := by
      apply RingHom.ext
      intro P
      change φ (aeval (u i) P) = P.eval₂ σ (z i)
      rw [aeval_def, hom_eval₂, hφ, hu]
    rw [hm, ← hmap, ← Polynomial.map_map, Polynomial.map_ne_zero_iff φ.injective]
  · simpa only [hu] using hb φ

/-- The radial estimate for an arbitrary subset of indexed roots. The
indices need not form an invariant subset. -/
theorem indexed_abs_log_le (hg : G ≠ 0) (hB : L < B)
    (hG : ∀ i, (G.coeff i).natDegree ≤ L) (hdv : H ∣ planeSpecialize B G)
    (hs : H.Separable) (h0 : H.coeff 0 ≠ 0) (hd : H.natDegree = d) (σ : K →+* ℂ)
    (z : Fin d → ℂ) (hz : Function.Injective z) (hr : ∀ i, H.eval₂ σ (z i) = 0)
    (t : Finset (Fin d)) (ht : ∀ i ∈ t, G.map (eval₂RingHom σ (z i)) ≠ 0)
    {C : ℝ} (hc : 0 ≤ C) (hbound : planeCoefficientHeight G ≤ C) :
    (∑ i ∈ t, |log ‖z i‖|) ≤
      2 * (Module.finrank ℚ K : ℝ) * (d * (C / ((B : ℝ) - L))) := by
  obtain ⟨s, _, hm, hb⟩ := one_place_complex_nonexceptional hg hB hG hdv hs h0 hd σ z hz hr
  have hsub : t ⊆ s := fun i hi => (hm i).mpr (ht i hi)
  have hcard : s.card ≤ d := by simpa only [Fintype.card_fin] using s.card_le_univ
  have hpos : 0 ≤ (B : ℝ) - L := sub_nonneg.mpr (Nat.cast_le.mpr hB.le)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
    (hb.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbound hpos)
    (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (div_nonneg hc hpos))

end Schinzel
