module

public import Schinzel.GaussLine
public import Schinzel.NormFlip
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Integral representatives of specializations of an absolute norm

All coefficients that occur on lines belong to a fixed finite set of
subset sums. A single integer clears their denominators. Shifting the
lowest exponent to zero gives an integral representative with uniformly
bounded coefficient sum and degree at most a fixed multiple of the
sup norm of the direction. No separation of the projected exponents
is needed.
-/

noncomputable section
namespace Schinzel
open Polynomial LaurentPolynomial

variable {n : ℕ} {K : Type*} [Field K]

theorem spec_rationalNorm_ne_zero [NumberField K] {J : Laurent K n}
    {a : Vec n} (ha : spec a J ≠ 0) : spec a (rationalNorm J) ≠ 0 := by
  rw [spec_rationalNorm]
  intro he
  have h := rationalNorm_spec (spec a J)
  rw [he, map_zero] at h
  refine (Finset.prod_ne_zero_iff.mpr ?_) h.symm
  intro σ _
  exact (map_ne_zero_iff _ (laurent_map_injective σ.toRingHom)).mpr ha

private theorem support_shift_spec {F : Laurent K n} {a : Vec n}
    {g : K[X]} {z : ℤ} (he : spec a F = g.toLaurent * T z)
    {i : ℕ} (hi : i ∈ g.support) :
    (i : ℤ) + z ∈ F.coeff.support.image (line a) := by
  have h : (i : ℤ) + z ∈ (spec a F).coeff.support := by
    rw [Finsupp.mem_support_iff, he, shifted_coeff]
    exact mem_support_iff.mp hi
  exact Finsupp.mapDomain_support h

/-- The bounds on cardinality and degree are valid even when terms cancel. -/
theorem shift_spec_bounds {F : Laurent K n} {a : Vec n}
    {g : K[X]} {z : ℤ} (hg : g.coeff 0 ≠ 0) (he : spec a F = g.toLaurent * T z) :
    g.support.card ≤ F.coeff.support.card ∧
    g.natDegree ≤ 2 * (n * F.coeff.support.sup radius) * radius a := by
  classical
  constructor
  · refine le_trans ?_ (Finset.card_image_le (s := F.coeff.support) (f := line a))
    refine Finset.card_le_card_of_injOn (fun i : ℕ => (i : ℤ) + z)
      (fun _ hi => support_shift_spec he hi) ?_
    intro i _ j _ hij
    exact Nat.cast_injective (add_right_cancel hij)
  · let R := F.coeff.support.sup radius
    have hb {i : ℕ} (hi : i ∈ g.support) :
        |(i : ℤ) + z| ≤ (n : ℤ) * R * radius a := by
      obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp (support_shift_spec he hi)
      rw [← hu']
      exact abs_dotProduct_le_of_inBox
        (v := u) (fun j => (inBox_radius u j).trans (Finset.le_sup (f := radius) hu)) a
    have hn : g ≠ 0 := by rintro rfl; simp at hg
    have h₀ := (abs_le.mp (hb (mem_support_iff.mpr hg))).1
    have h₁ := (abs_le.mp (hb (natDegree_mem_support_of_ne_zero hn))).2
    have h : (g.natDegree : ℤ) ≤ 2 * ((n : ℤ) * R) * radius a := by
      rw [mul_assoc 2]
      omega
    exact_mod_cast h

/-- All polynomials with coefficients in a given finite set of rationals
have integral scalar multiples with the same uniform coefficient bound. -/
private theorem clear_finite_coefficients (s : Finset ℚ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : ℚ[X], (∀ i, g.coeff i ∈ s) → g.coeff 0 ≠ 0 →
      ∃ Q : ℤ[X], Q.coeff 0 ≠ 0 ∧ Q.natDegree = g.natDegree ∧
        Associated g.toLaurent (Q.map (algebraMap ℤ ℚ)).toLaurent ∧
        (Q.map (algebraMap ℤ ℂ)).sum (fun _ x => ‖x‖) ≤ g.support.card * M := by
  obtain ⟨d, hd⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) s
  let b := algebraMap ℤ ℚ (d : ℤ)
  have hb : b ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective ℤ ℚ) d.prop
  let M := ∑ x ∈ s, ‖algebraMap ℚ ℂ (b * x)‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨M, hM, ?_⟩
  intro g hs hg
  have h : Polynomial.C b * g ∈ lifts (algebraMap ℤ ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_C_mul]
    obtain ⟨z, hz⟩ := hd _ (hs i)
    refine ⟨z, ?_⟩
    rw [Algebra.smul_def] at hz
    exact hz
  obtain ⟨Q, hQ⟩ := (mem_lifts _).mp h
  have he (i : ℕ) : algebraMap ℤ ℚ (Q.coeff i) = b * g.coeff i := by
    rw [← coeff_map, hQ, coeff_C_mul]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro h₀
    have := he 0
    rw [h₀, map_zero] at this
    exact mul_ne_zero hb hg this.symm
  · rw [← natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ) Q, hQ, natDegree_C_mul hb]
  · rw [hQ, map_mul]
    exact associated_unit_mul_right _ _ (IsUnit.map toLaurent (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb)))
  · let W := Q.map (algebraMap ℤ ℂ)
    have hsupp : W.support ⊆ g.support := by
      intro i hi
      apply mem_support_iff.mpr
      intro hi'
      have hneq := mem_support_iff.mp hi
      apply hneq
      rw [show W = _ from rfl, coeff_map, IsScalarTower.algebraMap_apply ℤ ℚ ℂ,
        he, hi', mul_zero, map_zero]
    have hc (i : ℕ) (_ : i ∈ W.support) : ‖W.coeff i‖ ≤ M := by
      dsimp only [W]
      rw [coeff_map, IsScalarTower.algebraMap_apply ℤ ℚ ℂ, he]
      exact Finset.single_le_sum (f := fun x => ‖algebraMap ℚ ℂ (b * x)‖)
        (fun _ _ => norm_nonneg _) (hs i)
    rw [Polynomial.sum_def]
    refine (Finset.sum_le_card_nsmul W.support _ M hc).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsupp)) hM

/-- Uniform integral representatives of the specializations of a rational Laurent polynomial. -/
theorem integral_spec_bound (F : Laurent ℚ n) :
    ∃ (B : ℝ) (C : ℕ), 1 ≤ B ∧ 0 < C ∧ ∀ a : Vec n, spec a F ≠ 0 →
      ∃ Q : ℤ[X], Q.coeff 0 ≠ 0 ∧
        (Q.map (algebraMap ℤ ℂ)).sum (fun _ x => ‖x‖) ≤ B ∧
        Q.natDegree ≤ C * radius a ∧
        Associated (spec a F) (Q.map (algebraMap ℤ ℚ)).toLaurent := by
  obtain ⟨s, hs⟩ := spec_coeff_finite F
  obtain ⟨M, hM, h⟩ := clear_finite_coefficients s
  refine ⟨max 1 (F.coeff.support.card * M), 2 * (n * F.coeff.support.sup radius) + 1,
    le_max_left _ _, Nat.succ_pos _, ?_⟩
  intro a ha
  obtain ⟨g, z, hg, he⟩ := exists_ordinary_shift ha
  have hc (i : ℕ) : g.coeff i ∈ s := by
    rw [← shifted_coeff g i z, ← he]
    exact hs _ _
  obtain ⟨Q, hQ, hd, heq, hb⟩ := h g hc hg
  obtain ⟨hc', hd'⟩ := shift_spec_bounds hg he
  refine ⟨Q, hQ, ?_, ?_, ?_⟩
  · exact hb.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') hM).trans (le_max_right _ _))
  · rw [hd]
    exact hd'.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · rw [he]
    exact (associated_mul_unit_left _ _ (isUnit_T _)).trans heq

/-- A bound for the integral equations obtained by taking the absolute norm
before specializing. Both constants are independent of the direction. -/
theorem normPolynomial_bound [NumberField K] (J : Laurent K n) :
    ∃ (B : ℝ) (C : ℕ), 1 ≤ B ∧ 0 < C ∧ ∀ a : Vec n, spec a J ≠ 0 →
      ∃ Q : ℤ[X], Q.coeff 0 ≠ 0 ∧
        (Q.map (algebraMap ℤ ℂ)).sum (fun _ x => ‖x‖) ≤ B ∧
        Q.natDegree ≤ C * radius a ∧
        Associated (spec a (rationalNorm J)) (Q.map (algebraMap ℤ ℚ)).toLaurent := by
  obtain ⟨B, C, hb, hc, h⟩ := integral_spec_bound (rationalNorm J)
  exact ⟨B, C, hb, hc, fun a ha => h a (spec_rationalNorm_ne_zero ha)⟩

end Schinzel
