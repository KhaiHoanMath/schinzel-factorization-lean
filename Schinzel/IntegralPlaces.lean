module

public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

/-!
# Finite places and algebraic integers

For a monic polynomial over a number field, integrality at all finite
places gives a monic equation over the ring of integers. The normalization
of a finite place also gives a uniform gap above one. Finally, a fixed
finite set of coefficients has bounded absolute values at all such places.
-/

namespace Schinzel
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem two_le_finitePlace {v : FinitePlace K} {x : K} (hx : 1 < v x) :
    2 ≤ v x := by
  rw [← FinitePlace.norm_embedding_eq] at hx ⊢
  exact FinitePlace.two_le_norm_of_one_lt_norm K _ hx

theorem finitePlace_le_one_iff {x : K} :
    (∀ v : FinitePlace K, v x ≤ 1) ↔ x ∈ (algebraMap (𝓞 K) K).range := by
  constructor
  · intro h
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro w
    have hw := h (FinitePlace.mk w)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
    apply (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).mp
    exact_mod_cast hw
  · rintro ⟨y, rfl⟩ v
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal y

theorem isIntegral_of_finite_coeff {L : Type*} [Field L] [Algebra K L]
    {x : L} {f : K[X]} (hf : f.Monic)
    (hc : ∀ (v : FinitePlace K) (i : ℕ), v (f.coeff i) ≤ 1)
    (hx : aeval x f = 0) : IsIntegral ℤ x := by
  have hl : f ∈ lifts (algebraMap (𝓞 K) K) :=
    (lifts_iff_coeff_lifts f).mpr fun i => finitePlace_le_one_iff.mp fun v => hc v i
  obtain ⟨g, hg, _, hm⟩ := lifts_and_natDegree_eq_and_monic hl hf
  let _ : Algebra (𝓞 K) L := ((algebraMap K L).comp (algebraMap (𝓞 K) K)).toAlgebra
  apply isIntegral_trans (A := 𝓞 K)
  refine ⟨g, hm, ?_⟩
  change aeval x g = 0
  rw [aeval_eq_aeval_map (φ := algebraMap (𝓞 K) K) rfl, hg, hx]

theorem finitePlace_uniform_single (x : K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ v : FinitePlace K, v x ≤ B := by
  by_cases hx : x = 0
  · exact ⟨1, le_rfl, fun v => by simp [hx]⟩
  have hf : {v : FinitePlace K | v x ≠ 1}.Finite := FinitePlace.hasFiniteMulSupport hx
  obtain ⟨b, hb⟩ := (hf.image fun v => v x).bddAbove
  refine ⟨max 1 b, le_max_left _ _, fun v => ?_⟩
  by_cases h : v x = 1
  · exact h.le.trans (le_max_left _ _)
  exact (hb ⟨v, h, rfl⟩).trans (le_max_right _ _)

theorem finitePlace_uniform (s : Finset K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (v : FinitePlace K) (x : K), x ∈ s → v x ≤ B := by
  choose b _ hb using finitePlace_uniform_single (K := K)
  obtain ⟨C, hC⟩ := (s.finite_toSet.image b).bddAbove
  exact ⟨max 1 C, le_max_left _ _, fun v x hx =>
    ((hb x v).trans (hC ⟨x, hx, rfl⟩)).trans (le_max_right _ _)⟩

end Schinzel
