module

public import Schinzel.FiniteGauss
public import Schinzel.IntegralPlaces
public import Schinzel.BoxWidth
public import Schinzel.EndRatio

@[expose] public section

/-!
# A uniform finite-place bound on factors on all lines

Each coefficient after specializing J to a line is a sum of a subset of
its original coefficients. Consequently all ratios of coefficients belong
to a fixed finite set, even in directions for which some exponents
coincide. Multiplicativity of the Gauss norm transfers the bound to every
ordinary divisor with nonzero constant coefficient.
-/

noncomputable section
namespace Schinzel
open NumberField Polynomial LaurentPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- One finite set contains every coefficient on every line. -/
theorem spec_coeff_finite (J : Laurent K n) :
    ∃ s : Finset K, ∀ (a : Vec n) (i : ℤ), (spec a J).coeff i ∈ s := by
  classical
  let σ := fun t : Finset (Vec n) => ∑ u ∈ t, J.coeff u
  refine ⟨J.coeff.support.powerset.image σ, fun a i => ?_⟩
  let t := J.coeff.support.filter (fun u => line a u = i)
  refine Finset.mem_image.mpr ⟨t, Finset.mem_powerset.mpr (Finset.filter_subset ..), ?_⟩
  change σ t = (J.coeff.mapDomain (line a)) i
  simp only [σ, t, Finset.sum_filter, Finsupp.mapDomain_apply, Finsupp.sum, Finsupp.single_apply]

/-- The ordinary polynomial obtained by shifting a Laurent polynomial
inherits every coefficient without rescaling. -/
theorem shifted_coeff (g : K[X]) (i : ℕ) (z : ℤ) :
    (g.toLaurent * T z).coeff ((i : ℤ) + z) = g.coeff i := by
  rw [T, AddMonoidAlgebra.coeff_mul_single_add, mul_one, coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding (R := ℤ)).injective _ i

variable [NumberField K]

/-- Dividing out a polynomial cannot increase the Gauss norm relative
to the leading term. -/
theorem gauss_bound_of_dvd {f g : K[X]} (hg : g ≠ 0) (hd : f ∣ g)
    {v : FinitePlace K} {B : ℝ} (hb : 0 ≤ B)
    (h : gauss v g ≤ B * v g.leadingCoeff) :
    gauss v f ≤ B * v f.leadingCoeff := by
  obtain ⟨t, rfl⟩ := hd
  rw [gauss_mul, leadingCoeff_mul, map_mul, ← mul_assoc] at h
  apply le_of_mul_le_mul_right _ (gauss_pos v (right_ne_zero_of_mul hg))
  exact h.trans (mul_le_mul_of_nonneg_left (le_gauss_leadingCoeff v t)
    (mul_nonneg hb (v.val.nonneg _)))

/-- A bound for every ordinary divisor of every nonzero specialization
at all the finite places of the ground field. -/
theorem gauss_divisor_bound (J : Laurent K n) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a : Vec n, spec a J ≠ 0 → ∀ f : K[X],
      f.coeff 0 ≠ 0 → f.toLaurent ∣ spec a J →
      ∀ v : FinitePlace K, gauss v f ≤ B * v f.leadingCoeff := by
  classical
  obtain ⟨s, hs⟩ := spec_coeff_finite J
  obtain ⟨B, hB, hb⟩ := finitePlace_uniform ((s ×ˢ s).image (fun t => t.1 / t.2))
  refine ⟨B, hB, ?_⟩
  intro a ha f hf hd v
  obtain ⟨g, z, hg, he⟩ := exists_ordinary_shift ha
  have hn : g ≠ 0 := by rintro rfl; simp at hg
  have hfg : f ∣ g := by
    rw [he] at hd
    exact (RankOne.toLaurent_dvd_iff hf).mp
      (hd.trans (associated_mul_unit_right _ _ (isUnit_T _)).symm.dvd)
  have hc (i : ℕ) : g.coeff i ∈ s := by
    rw [← shifted_coeff g i z, ← he]
    exact hs _ _
  apply gauss_bound_of_dvd hn hfg (zero_le_one.trans hB)
  apply gauss_le_of_forall
  intro i
  have hi := hb v _ (Finset.mem_image_of_mem (a := (g.coeff i, g.leadingCoeff)) (fun t : K × K => t.1 / t.2)
    (Finset.mem_product.mpr ⟨hc i, hc g.natDegree⟩))
  change v (g.coeff i / g.leadingCoeff) ≤ B at hi
  rw [map_div₀] at hi
  exact (div_le_iff₀ (v.val.pos (leadingCoeff_ne_zero.mpr hn))).mp hi

/-- In particular the same bound applies to the nontorsion part. -/
theorem gauss_line_bound (J : Laurent K n) :
    ∃ B : ℝ, 1 ≤ B ∧ Outside (fun a => ∀ f : K[X], f.coeff 0 ≠ 0 →
      Associated (core (spec a J)) f.toLaurent →
      ∀ v : FinitePlace K, gauss v f ≤ B * v f.leadingCoeff) := by
  obtain ⟨B, hB, hb⟩ := gauss_divisor_bound J
  refine ⟨B, hB, ∅, ?_⟩
  intro a _ f hf h
  have ha : spec a J ≠ 0 := by
    intro he
    have hz := (h.eq_zero_iff.mp (by simp [he, core]))
    rw [toLaurent_eq_zero] at hz
    exact hf (by simp [hz])
  exact hb a ha f hf (h.symm.dvd.trans (isCore_core ha).dvd)

end Schinzel
