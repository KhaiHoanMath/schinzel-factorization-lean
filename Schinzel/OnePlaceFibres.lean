module

public import Schinzel.OnePlaceConjugates
public import Schinzel.OnePlaceTruncation
public import Schinzel.CoverRootHeightExtension
public import Schinzel.CoverExceptional

@[expose] public section

/-!
# The nonexceptional roots on the power line

A vanishing fibre is invariant under conjugation over K. Thus a single
set of indices works for all complex embeddings, with only L omissions
and a bound for the total radial displacement.
-/

noncomputable section
namespace Schinzel
open Polynomial NumberField Real

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {H : K[X]}
  {G : Polynomial (K[X])} {d L B : ℕ}

theorem fibre_conjugate {x y : E} (φ ψ : E →+* ℂ)
    (he : ψ.comp (algebraMap K E) = φ.comp (algebraMap K E)) (hy : ψ y = φ x)
    (hx : G.map (aeval x).toRingHom ≠ 0) : G.map (aeval y).toRingHom ≠ 0 := by
  intro h
  apply hx
  ext m
  have hc := congrArg (fun p : E[X] => p.coeff m) h
  simp only [coeff_map, coeff_zero] at hc ⊢
  change aeval y (G.coeff m) = 0 at hc
  change aeval x (G.coeff m) = 0
  apply φ.injective
  rw [map_zero, aeval_def, hom_eval₂, ← he, ← hy, ← hom_eval₂, ← aeval_def, hc, map_zero]

theorem root_conjugate {a : K} (ha : a ≠ 0) (z : Fin d → E)
    (he : H.map (algebraMap K E) = C (algebraMap K E a) * ∏ i, (X - C (z i)))
    (φ ψ : E →+* ℂ) (hψ : ψ.comp (algebraMap K E) = φ.comp (algebraMap K E)) (i : Fin d) :
    ∃ j, ψ (z j) = φ (z i) := by
  have h : ((H.map (algebraMap K E)).map ψ).eval (φ (z i)) = 0 := by
    rw [Polynomial.map_map, hψ, ← Polynomial.map_map, eval_map_apply,
      upperCut_root_of_dvd _ (dvd_refl H) z he i, map_zero]
  rw [he, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, eval_mul, eval_C,
    eval_prod] at h
  have hn := (_root_.map_ne_zero ψ).mpr ((_root_.map_ne_zero (algebraMap K E)).mpr ha)
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hn)
  rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, sub_eq_zero] at hj
  exact ⟨j, hj.symm⟩

variable [NumberField K] [NumberField E]

theorem nonexceptional_abs_log_le (hB : L < B) (hG : ∀ i, (G.coeff i).natDegree ≤ L)
    (hdv : H ∣ planeSpecialize B G) {a : K} (ha : a ≠ 0)
    (z : Fin d → E) (hz : Function.Injective z)
    (he : H.map (algebraMap K E) = C (algebraMap K E a) * ∏ i, (X - C (z i)))
    (s : Finset (Fin d)) (hs : ∀ i, i ∈ s ↔ G.map (aeval (z i)).toRingHom ≠ 0)
    (φ : E →+* ℂ) :
    (∑ i ∈ s, |log ‖φ (z i)‖|) ≤
      2 * (Module.finrank ℚ K : ℝ) * (s.card * (planeCoefficientHeight G / ((B : ℝ) - L))) := by
  have hc (ψ : E →+* ℂ) (hψ : ψ.comp (algebraMap K E) = φ.comp (algebraMap K E))
      (i : Fin d) (hi : i ∈ s) : ∃ j ∈ s, ψ (z j) = φ (z i) := by
    obtain ⟨j, hj⟩ := root_conjugate ha z he φ ψ hψ i
    exact ⟨j, (hs j).mpr (fibre_conjugate φ ψ hψ hj ((hs i).mp hi)), hj⟩
  refine (conjugates_abs_log_le K z hz s φ hc).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => powerLine_height_div hB hG ((hs i).mp hi) ?_
  rw [aeval_def, eval₂_eq_eval_map]
  exact upperCut_root_of_dvd _ hdv z he i

/-- The same subset controls all infinite places and all covers. -/
theorem one_place_nonexceptional (hg : G ≠ 0) (hB : L < B)
    (hG : ∀ i, (G.coeff i).natDegree ≤ L) (hdv : H ∣ planeSpecialize B G)
    {a : K} (ha : a ≠ 0) (z : Fin d → E) (hz : Function.Injective z)
    (he : H.map (algebraMap K E) = C (algebraMap K E a) * ∏ i, (X - C (z i))) :
    ∃ s : Finset (Fin d), d - s.card ≤ L ∧
      (∀ i, i ∈ s ↔ G.map (aeval (z i)).toRingHom ≠ 0) ∧
      ∀ φ : E →+* ℂ, (∑ i ∈ s, |log ‖φ (z i)‖|) ≤
        2 * (Module.finrank ℚ K : ℝ) * (s.card * (planeCoefficientHeight G / ((B : ℝ) - L))) := by
  classical
  let s := Finset.univ.filter fun i => G.map (aeval (z i)).toRingHom ≠ 0
  have hs (i : Fin d) : i ∈ s ↔ G.map (aeval (z i)).toRingHom ≠ 0 :=
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  refine ⟨s, ?_, hs, nonexceptional_abs_log_le hB hG hdv ha z hz he s hs⟩
  have hx : ∀ i ∈ sᶜ, G.map (aeval (z i)).toRingHom = 0 := fun i hi =>
    Classical.byContradiction fun h => (Finset.mem_compl.mp hi) ((hs i).mpr h)
  simpa only [Finset.card_compl, Fintype.card_fin] using
    exceptional_fibre_indices hg hG z hz sᶜ hx

end Schinzel
