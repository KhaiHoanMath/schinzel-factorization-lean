module

public import Schinzel.Smith

@[expose] public section

/-!
# The extreme coefficients of a specialization

When the projection separates the support, the two extreme exponents
of the univariate equation arise from distinct vertices. Shifting by
the least exponent leaves the coefficients unchanged. We also record
the statement before a coefficient extension, for use with Eisenstein's
criterion over the integers.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra LaurentPolynomial
open scoped Polynomial

variable {R K : Type*} [CommRing R] [Field K] {n : ℕ} {a : Vec n}

section Coefficients
variable {F : Laurent R n} (φ : R →+* K)

/-- The polynomial with the original coefficients obtained after shifting the
exponents of the specialization by their least value. -/
private def shiftedLine (F : Laurent R n) (d : Vec n → ℕ) : R[X] :=
  ∑ v ∈ F.coeff.support, Polynomial.monomial (d v) (F.coeff v)

private theorem shiftedLine_coeff {d : Vec n → ℕ}
    (hi : Set.InjOn d (F.coeff.support : Set (Vec n)))
    {v : Vec n} (hv : v ∈ F.coeff.support) :
    (shiftedLine F d).coeff (d v) = F.coeff v := by
  rw [shiftedLine, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem v hv,
    Polynomial.coeff_monomial, Finsupp.single_eq_same]
  intro w hw hne
  rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (fun he ↦ hne (hi hw hv he.symm))]

private theorem shiftedLine_missing {d : Vec n → ℕ} {i : ℕ}
    (h : ∀ v ∈ F.coeff.support, d v ≠ i) :
    (shiftedLine F d).coeff i = 0 := by
  rw [shiftedLine, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro v hv
  rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (h v hv).symm]

private theorem associated_shiftedLine {d : Vec n → ℕ} {z : ℤ}
    (hd : ∀ v ∈ F.coeff.support, (d v : ℤ) = line a v - z) :
    Associated (spec a (mapRingHom (Vec n) φ F))
      ((shiftedLine F d).map φ).toLaurent := by
  let g := ((shiftedLine F d).map φ).toLaurent
  suffices h : spec a (mapRingHom (Vec n) φ F) = g * T z by
    rw [h]
    exact associated_mul_unit_left _ _ (isUnit_T _)
  have hsum : F = ∑ v ∈ F.coeff.support, single v (F.coeff v) :=
    (AddMonoidAlgebra.sum_coeff_single F).symm
  unfold g shiftedLine
  conv => lhs; rw [hsum, map_sum, map_sum]
  rw [Polynomial.map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [mapRingHom_single, spec_single, single_eq_C_mul_T, Polynomial.map_monomial,
    Polynomial.toLaurent_C_mul_T, mul_T_assoc, hd v hv, sub_add_cancel]
  rfl

/-- No collisions occur, so every nonzero coefficient is inherited from
one point of the original support. In particular, the two extremes come
from distinct points. -/
theorem line_coeff_endpoints (hcard : 2 ≤ F.coeff.support.card)
    (hi : Set.InjOn (line a) (F.coeff.support : Set (Vec n))) :
    ∃ (f : R[X]) (v w : Vec n), Smith.Vertex F.coeff.support v ∧
      Smith.Vertex F.coeff.support w ∧ w ≠ v ∧
      Associated (spec a (mapRingHom (Vec n) φ F)) (f.map φ).toLaurent ∧
      0 < f.natDegree ∧ f.leadingCoeff = F.coeff v ∧ f.coeff 0 = F.coeff w ∧
      ∀ i < f.natDegree, f.coeff i = 0 ∨
        ∃ u ∈ F.coeff.support, u ≠ v ∧ f.coeff i = F.coeff u := by
  have hn : F.coeff.support.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image _ (line a) hn
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ (line a) hn
  have hlt : line a w < line a v := by
    by_contra! h
    have hall (u) (hu : u ∈ F.coeff.support) : u = v :=
      hi hu hv (le_antisymm (hmax _ hu) (h.trans (hmin _ hu)))
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hcard
    exact hne ((hall x hx).trans (hall y hy).symm)
  let d (u : Vec n) := (line a u - line a w).natAbs
  have hd (u) (hu : u ∈ F.coeff.support) : (d u : ℤ) = line a u - line a w :=
    Int.natAbs_of_nonneg (sub_nonneg.mpr (hmin _ hu))
  have hinj : Set.InjOn d (F.coeff.support : Set (Vec n)) := by
    intro x hx y hy he
    apply hi hx hy
    exact sub_left_injective ((hd x hx).symm.trans ((congrArg Nat.cast he).trans (hd y hy)))
  have hdv : (shiftedLine F d).natDegree = d v := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro i h
      apply shiftedLine_missing
      intro u hu he
      have h₁ := hd u hu
      have h₂ := hd v hv
      have h₃ := hmax u hu
      omega
    · rw [shiftedLine_coeff hinj hv]
      exact Finsupp.mem_support_iff.mp hv
  have hmax' : Smith.Vertex F.coeff.support v := by
    refine ⟨hv, line a, fun u hu hne ↦ ?_⟩
    exact lt_of_le_of_ne (hmax u hu) (fun he ↦ hne (hi hu hv he))
  have hmin' : Smith.Vertex F.coeff.support w := by
    refine ⟨hw, -(line a), fun u hu hne ↦ ?_⟩
    exact neg_lt_neg (lt_of_le_of_ne (hmin u hu) (fun he ↦ hne (hi hu hw he.symm)))
  refine ⟨shiftedLine F d, v, w, hmax', hmin', ne_of_apply_ne _ hlt.ne,
    associated_shiftedLine φ hd, ?_, ?_, ?_, ?_⟩
  · rw [hdv]
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr hlt.ne')
  · rw [Polynomial.leadingCoeff, hdv, shiftedLine_coeff hinj hv]
  · have h := shiftedLine_coeff hinj hw
    simpa only [show d w = 0 by simp [d]] using h
  · intro i hlow
    rw [hdv] at hlow
    by_cases h : ∃ u ∈ F.coeff.support, d u = i
    · obtain ⟨u, hu, rfl⟩ := h
      exact Or.inr ⟨u, hu, ne_of_apply_ne _ hlow.ne, shiftedLine_coeff hinj hu⟩
    · push Not at h
      exact Or.inl (shiftedLine_missing h)

end Coefficients

/-- Shift the lowest exponent to zero. Both endpoint coefficients come
from the original support, with no extra factor from normalization. -/
theorem spec_endpoints {F : Laurent K n} (hcard : 2 ≤ F.coeff.support.card)
    (ha : Generic (collisionSet F) a) :
    ∃ (g : K[X]) (v w : Vec n), v ∈ F.coeff.support ∧ w ∈ F.coeff.support ∧ v ≠ w ∧
      g.coeff 0 ≠ 0 ∧ Associated (spec a F) g.toLaurent ∧
      g.coeff 0 = F.coeff v ∧ g.leadingCoeff = F.coeff w := by
  obtain ⟨g, w, v, hw, hv, hne, hass, _, hl, hc, _⟩ :=
    line_coeff_endpoints (RingHom.id K) hcard (support_separated F ha)
  refine ⟨g, v, w, hv.1, hw.1, hne, ?_, ?_, hc, hl⟩
  · rw [hc]
    exact Finsupp.mem_support_iff.mp hv.1
  · have hid : mapRingHom (Vec n) (RingHom.id K) F = F := by
      ext i
      rw [coeff_mapRingHom]
      rfl
    simpa only [hid, Polynomial.map_id] using hass

end Schinzel
