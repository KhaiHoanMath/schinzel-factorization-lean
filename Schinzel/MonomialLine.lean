module

public import Schinzel.EisensteinLine
public import Schinzel.GenericIrreducibility

@[expose] public section

/-!
# Specializations that are monomials modulo a prime

The single coefficient prime to p need not be a vertex coefficient. We
keep track of its exponent when translating a Laurent specialization into
an ordinary polynomial, together with the two extreme coefficients.
-/

namespace Schinzel
open AddMonoidAlgebra LaurentPolynomial
open scoped Polynomial

variable {n p : ℕ} {F : Laurent ℤ n}

/-- Reduction modulo p leaves a single term, and no vertex coefficient
vanishes modulo the square of p. -/
structure MonomialAt (F : Laurent ℤ n) (p : ℕ) : Prop where
  prime : p.Prime
  single : ∃ v ∈ F.coeff.support, ¬ (p : ℤ) ∣ F.coeff v ∧
    ∀ u ∈ F.coeff.support, u ≠ v → (p : ℤ) ∣ F.coeff u
  vertices : ∀ v, Smith.Vertex F.coeff.support v → ¬ (p : ℤ)^2 ∣ F.coeff v

/-- Translating the minimum exponent to zero preserves the unique term
modulo p. The extremal exponents come from vertices of the support. -/
theorem MonomialAt.specialization (h : MonomialAt F p)
    (hcard : 2 ≤ F.coeff.support.card) {a : Vec n}
    (ha : Generic (collisionSet (rational F)) a) :
    ∃ f : ℤ[X], 0 < f.natDegree ∧
      Associated (spec a (rational F)) (f.map (algebraMap ℤ ℚ)).toLaurent ∧
      f.coeff 0 ≠ 0 ∧
      (∃ i, ¬ (p : ℤ) ∣ f.coeff i ∧ ∀ j, j ≠ i → (p : ℤ) ∣ f.coeff j) ∧
      ¬ (p : ℤ)^2 ∣ f.leadingCoeff ∧ ¬ (p : ℤ)^2 ∣ f.coeff 0 := by
  obtain ⟨t, ht, hpt, hu⟩ := h.single
  have hi := support_separated _ ha
  rw [support_rational] at hi
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image F.coeff.support (line a) ⟨t, ht⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image F.coeff.support (line a) ⟨t, ht⟩
  have hmax' : Smith.Vertex F.coeff.support v :=
    ⟨hv, line a, fun u hmem hne =>
      lt_of_le_of_ne (hmax u hmem) (fun he => hne (hi hmem hv he))⟩
  have hmin' : Smith.Vertex F.coeff.support w :=
    ⟨hw, -(line a), fun u hmem hne =>
      neg_lt_neg (lt_of_le_of_ne (hmin u hmem) (fun he => hne (hi hmem hw he.symm)))⟩
  let d (u : Vec n) := (line a u - line a w).natAbs
  have hd (u) (hmem : u ∈ F.coeff.support) : (d u : ℤ) = line a u - line a w :=
    Int.natAbs_of_nonneg (sub_nonneg.mpr (hmin _ hmem))
  have hinj : Set.InjOn d (F.coeff.support : Set (Vec n)) := by
    intro x hx y hy he
    apply hi hx hy
    exact sub_left_injective ((hd x hx).symm.trans ((congrArg Nat.cast he).trans (hd y hy)))
  let f := ∑ u ∈ F.coeff.support, Polynomial.monomial (d u) (F.coeff u)
  have hc (u) (hmem : u ∈ F.coeff.support) : f.coeff (d u) = F.coeff u := by
    unfold f
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem u hmem,
      Polynomial.coeff_monomial, Finsupp.single_eq_same]
    intro x hx hx'
    rw [Polynomial.coeff_monomial,
      Finsupp.single_eq_of_ne (fun he => hx' (hinj hx hmem he.symm))]
  have hdeg : f.natDegree = d v := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi'
      unfold f
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun u hmem => ?_
      have hd' : d u ≤ d v := by
        have hx := hd u hmem
        have hy := hd v hv
        have hx' := hmax u hmem
        omega
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (hd'.trans_lt hi').ne']
    · rw [hc _ hv]
      exact Finsupp.mem_support_iff.mp hv
  have hz : f.coeff 0 = F.coeff w := by simpa [d] using hc _ hw
  refine ⟨f, ?_, ?_, hz.symm ▸ Finsupp.mem_support_iff.mp hw, ?_, ?_, ?_⟩
  · rw [hdeg]
    apply Int.natAbs_pos.mpr
    intro he
    have hall (u) (hmem : u ∈ F.coeff.support) : u = v :=
      hi hmem hv (le_antisymm (hmax _ hmem) ((sub_eq_zero.mp he).le.trans (hmin _ hmem)))
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hcard
    exact hne ((hall x hx).trans (hall y hy).symm)
  · suffices he : spec a (rational F) =
        (f.map (algebraMap ℤ ℚ)).toLaurent * T (line a w) by
      rw [he]
      exact associated_mul_unit_left _ _ (isUnit_T _)
    have hsum : F = ∑ u ∈ F.coeff.support, AddMonoidAlgebra.single u (F.coeff u) :=
      (AddMonoidAlgebra.sum_coeff_single F).symm
    unfold f rational
    conv => lhs; rw [hsum, map_sum, map_sum]
    rw [Polynomial.map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hmem => ?_
    rw [mapRingHom_single, spec_single, single_eq_C_mul_T, Polynomial.map_monomial,
      Polynomial.toLaurent_C_mul_T, mul_T_assoc, hd u hmem, sub_add_cancel]
    rfl
  · refine ⟨d t, by rwa [hc _ ht], ?_⟩
    intro j hj
    unfold f
    rw [Polynomial.finsetSum_coeff]
    apply Finset.dvd_sum
    intro u hmem
    by_cases he : d u = j
    · subst j
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
      exact hu u hmem (ne_of_apply_ne d hj)
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm he)]
      exact dvd_zero _
  · rw [Polynomial.leadingCoeff, hdeg, hc _ hv]
    exact h.vertices _ hmax'
  · rw [hz]
    exact h.vertices _ hmin'

/-- The same prime witnesses the two extreme valuation bounds for all
directions outside the collision hyperplanes. -/
theorem MonomialAt.outside (h : MonomialAt F p) (hn : 0 < n)
    (hr : FullRank (rational F)) :
    Outside (fun a => ∃ f : ℤ[X],
      Associated (spec a (rational F)) (f.map (algebraMap ℤ ℚ)).toLaurent ∧
      f.coeff 0 ≠ 0 ∧
      (∃ i, ¬ (p : ℤ) ∣ f.coeff i ∧ ∀ j, j ≠ i → (p : ℤ) ∣ f.coeff j) ∧
      ¬ (p : ℤ)^2 ∣ f.leadingCoeff ∧ ¬ (p : ℤ)^2 ∣ f.coeff 0) := by
  have hcard : 2 ≤ F.coeff.support.card := by simpa only [support_rational] using hr.two_terms hn
  refine ⟨collisionSet (rational F), ?_⟩
  intro a ha
  obtain ⟨f, _, hf⟩ := h.specialization hcard ha
  exact ⟨f, hf⟩

end Schinzel
