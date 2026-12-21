module

public import Schinzel.CoverHeight
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.RamificationInertia.Basic

@[expose] public section

/-!
# Extension of scalars in the coefficient height

Above a finite place the logarithms of the Gauss norms scale with the
products of ramification indices and inertia degrees. At infinity, count
each embedding separately. The two sums acquire the same factor [E : K].
-/

noncomputable section
namespace Schinzel
open Polynomial NumberField Real IsDedekindDomain
variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

private def placeBelow (K : Type*) [Field K] [NumberField K] [Algebra K E]
    (w : FinitePlace E) : FinitePlace K :=
  FinitePlace.mk (w.maximalIdeal.under (𝓞 K))

private theorem liesOver_iff_below (v : FinitePlace K) (w : FinitePlace E) :
    w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal ↔ placeBelow K w = v := by
  rw [← FinitePlace.maximalIdeal_inj, placeBelow, FinitePlace.maximalIdeal_mk,
    HeightOneSpectrum.ext_iff, Ideal.liesOver_iff]
  exact eq_comm

private theorem gauss_above (v : FinitePlace K) (w : FinitePlace E)
    [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal] (p : K[X]) :
    gauss w (p.map (algebraMap K E)) = gauss v p ^
      (w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
        w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)) := by
  have he (a : K) : w (algebraMap K E a) = v a ^
      (w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
        w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)) := by
    have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
      v.maximalIdeal w.maximalIdeal a
    simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding_eq]
      using h
  apply le_antisymm
  · apply gauss_le_of_forall
    intro i
    rw [coeff_map, he]
    exact pow_le_pow_left₀ (v.val.nonneg _) (le_gauss v p i) _
  · obtain ⟨i, hi⟩ := exists_eq_gauss v p
    rw [hi, ← he, ← coeff_map]
    exact le_gauss w _ _

open scoped Classical in
private theorem primesOver_sum_log (p : K[X]) (v : FinitePlace K)
    (T : Finset (FinitePlace E))
    (ht : ∀ w, log (gauss w (p.map (algebraMap K E))) ≠ 0 → w ∈ T) :
    (∑ w ∈ T with placeBelow K w = v, log (gauss w (p.map (algebraMap K E)))) =
      Module.finrank K E * log (gauss v p) := by
  classical
  let P := v.maximalIdeal.asIdeal
  by_cases hv : log (gauss v p) = 0
  · rw [hv, mul_zero]
    apply Finset.sum_eq_zero
    intro w hw
    have := (liesOver_iff_below v w).mpr (Finset.mem_filter.mp hw).2
    rw [gauss_above v, log_pow, hv, mul_zero]
  have hsum : (∑ q : P.primesOver (𝓞 E),
      q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K)) = Module.finrank K E := by
    rw [Ideal.sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E]
  rw [← hsum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_bij (fun w hw => (⟨w.maximalIdeal.asIdeal, w.maximalIdeal.isPrime,
    (liesOver_iff_below v w).mpr (Finset.mem_filter.mp hw).2⟩ : P.primesOver (𝓞 E)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro w _ z _ h
    exact FinitePlace.maximalIdeal_injective
      (HeightOneSpectrum.ext_iff.mpr (congrArg Subtype.val h))
  · intro q _
    let m : HeightOneSpectrum (𝓞 E) := ⟨q.1, q.2.1,
      Ideal.ne_bot_of_mem_primesOver v.maximalIdeal.ne_bot q.2⟩
    let w := FinitePlace.mk m
    have he : w.maximalIdeal.asIdeal = q.val := by
      rw [show w = FinitePlace.mk m from rfl, FinitePlace.maximalIdeal_mk]
    have hl : w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := he.symm ▸ q.2.2
    refine ⟨w, Finset.mem_filter.mpr ⟨ht w ?_, (liesOver_iff_below v w).mp hl⟩, Subtype.ext he⟩
    rw [gauss_above v, log_pow]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (mul_pos
      (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
      (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))).ne') hv
  · intro w hw
    have := (liesOver_iff_below v w).mpr (Finset.mem_filter.mp hw).2
    rw [gauss_above v, log_pow]

theorem sum_gauss_map (E : Type*) [Field E] [NumberField E] [Algebra K E]
    {p : K[X]} (hp : p ≠ 0) :
    (∑ᶠ w : FinitePlace E, log (gauss w (p.map (algebraMap K E)))) =
      Module.finrank K E * ∑ᶠ v : FinitePlace K, log (gauss v p) := by
  classical
  have h₁ := gauss_log_support hp
  have h₂ := gauss_log_support ((Polynomial.map_ne_zero_iff (algebraMap K E).injective).mpr hp)
  let T := h₂.toFinset
  let S := h₁.toFinset ∪ T.image (placeBelow K)
  have he : ∀ w ∈ T, placeBelow K w ∈ S := fun w hw =>
    Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hw))
  have hs : h₁.toFinset ⊆ S := Finset.subset_union_left
  rw [finsum_eq_sum_of_support_toFinset_subset _ h₂ (show h₂.toFinset ⊆ T from le_rfl),
    finsum_eq_sum_of_support_toFinset_subset _ h₁ hs, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to he]
  exact Finset.sum_congr rfl fun v _ => primesOver_sum_log p v T
    (fun _ h => (Set.Finite.mem_toFinset _).mpr h)

theorem infinitePlace_sum (f : InfinitePlace K → ℝ) :
    (∑ v, v.mult * f v) = ∑ σ : K →+* ℂ, f (InfinitePlace.mk σ) := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ InfinitePlace.mk f]
  simp_rw [Finset.sum_const, nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]

open scoped Classical in
theorem extensions_card (E : Type*) [Field E] [NumberField E] [Algebra K E]
    (σ : K →+* ℂ) :
    (Finset.univ.filter (fun τ : E →+* ℂ => τ.comp (algebraMap K E) = σ)).card =
      Module.finrank K E := by
  let : Algebra K ℂ := σ.toAlgebra
  rw [← AlgHom.card K E ℂ, ← Finset.card_univ]
  symm
  apply Finset.card_nbij AlgHom.toRingHom _ AlgHom.toRingHom_injective.injOn
  · intro τ hτ
    have he := (Finset.mem_filter.mp hτ).2
    refine ⟨⟨τ, fun x => ?_⟩, Finset.mem_univ _, rfl⟩
    exact DFunLike.congr_fun he x
  · intro τ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, RingHom.ext fun x => τ.commutes x⟩

theorem extension_sum (E : Type*) [Field E] [NumberField E] [Algebra K E]
    (f : (K →+* ℂ) → ℝ) :
    (∑ τ : E →+* ℂ, f (τ.comp (algebraMap K E))) =
      Module.finrank K E * ∑ σ : K →+* ℂ, f σ := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ (fun τ : E →+* ℂ => τ.comp (algebraMap K E)) f, Finset.mul_sum]
  simp_rw [Finset.sum_const, nsmul_eq_mul, extensions_card E]

theorem sum_infinite_map (E : Type*) [Field E] [NumberField E] [Algebra K E] (p : K[X]) :
    (∑ w : InfinitePlace E, w.mult * log (∑ i ∈ (p.map (algebraMap K E)).support,
      w ((p.map (algebraMap K E)).coeff i))) =
      Module.finrank K E * ∑ v : InfinitePlace K, v.mult * log (∑ i ∈ p.support, v (p.coeff i)) := by
  rw [infinitePlace_sum (fun w => log (∑ i ∈ (p.map (algebraMap K E)).support,
      w ((p.map (algebraMap K E)).coeff i))),
    infinitePlace_sum (fun v => log (∑ i ∈ p.support, v (p.coeff i))),
    support_map_of_injective _ (algebraMap K E).injective]
  simp only [InfinitePlace.apply, coeff_map]
  exact extension_sum E (fun σ => log (∑ i ∈ p.support, ‖σ (p.coeff i)‖))

theorem coefficientHeight_map (E : Type*) [Field E] [NumberField E] [Algebra K E] (p : K[X]) :
    coefficientHeight (p.map (algebraMap K E)) = coefficientHeight p := by
  by_cases hp : p = 0
  · simp [hp, coefficientHeight]
  have hd : (Module.finrank K E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [coefficientHeight, coefficientHeight, sum_gauss_map E hp, sum_infinite_map E,
    ← mul_add, ← Module.finrank_mul_finrank ℚ K E, Nat.cast_mul,
    mul_comm (Module.finrank ℚ K : ℝ), mul_div_mul_left _ _ hd]

end Schinzel
