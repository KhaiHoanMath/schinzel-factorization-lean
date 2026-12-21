module

public import Schinzel.TheoremA
public import Mathlib.Algebra.Order.Group.PiLex

@[expose] public section

/-!
# Normalizing Laurent factors

A nonzero Laurent polynomial has a unique associate whose lexicographically
least exponent is zero and whose coefficient there is one. Products preserve
this normalization. The description of Laurent units uses the support
comparison for scalar multipliers.
-/

noncomputable section

namespace Schinzel
open AddMonoidAlgebra
variable {K : Type*} [Field K] {n : ℕ} {P Q : Laurent K n}

/-- The lexicographically first term is the constant term, with coefficient one. -/
def Normal (P : Laurent K n) : Prop :=
  P.coeff 0 = 1 ∧ ∀ v ∈ P.coeff.support, toLex (0 : Vec n) ≤ toLex v

theorem Normal.ne_zero (hp : Normal P) : P ≠ 0 := by
  intro h
  apply (zero_ne_one : (0 : K) ≠ 1)
  simpa [h] using hp.1

theorem Normal.one : Normal (1 : Laurent K n) := by
  rw [Normal, one_def, coeff_single, Finsupp.support_single _ one_ne_zero]
  simp

theorem Normal.mul (hp : Normal P) (hq : Normal Q) : Normal (P * Q) := by
  have hu : UniqueAdd P.coeff.support Q.coeff.support 0 0 := by
    intro v w hv hw h
    have he : toLex v + toLex w = 0 := by rw [← toLex_add, h, zero_add, toLex_zero]
    obtain ⟨hv0, hw0⟩ := (add_eq_zero_iff_of_nonneg (hp.2 v hv) (hq.2 w hw)).mp he
    exact ⟨toLex.injective hv0, toLex.injective hw0⟩
  constructor
  · simpa only [zero_add, hp.1, hq.1, one_mul] using coeff_mul_add_of_uniqueAdd hu
  · intro x hx
    obtain ⟨v, hv, w, hw, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset P Q hx)
    rw [toLex_add]
    exact add_nonneg (hp.2 v hv) (hq.2 w hw)

theorem monomial_unit (v : Vec n) {r : K} (hr : r ≠ 0) :
    IsUnit (single v r : Laurent K n) := by
  apply isUnit_iff_exists_inv.mpr
  exact ⟨single (-v) r⁻¹, by rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ hr, one_def]⟩

private theorem support_nonempty_of_ne_zero (h : P ≠ 0) : P.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr (fun he ↦ h (coeff_injective (he.trans coeff_zero.symm)))

/-- Translate the least exponent to zero and divide by its coefficient. -/
theorem exists_normal (h : P ≠ 0) : ∃ Q, Normal Q ∧ Associated P Q := by
  obtain ⟨v, hv, hmin⟩ :=
    Finset.exists_min_image P.coeff.support toLex (support_nonempty_of_ne_zero h)
  have hc := Finsupp.mem_support_iff.mp hv
  refine ⟨single (-v) (P.coeff v)⁻¹ * P, ⟨?_, ?_⟩,
    (associated_unit_mul_left _ _ (monomial_unit _ (inv_ne_zero hc))).symm⟩
  · rw [coeff_single_mul_apply, neg_neg, add_zero, inv_mul_cancel₀ hc]
  · intro w hw
    have hs : v + w ∈ P.coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_single_mul_apply, neg_neg] at hw
      exact Finsupp.mem_support_iff.mpr (mul_ne_zero_iff.mp hw).2
    have hle := hmin _ hs
    rw [toLex_add] at hle
    exact le_of_add_le_add_left (a := toLex v) (by rwa [toLex_zero, add_zero])

/-- Every Laurent unit is a nonzero scalar times a monomial. For a unit
`U`, choose any exponent `v` in its support. Multiplication by `U⁻¹ T^v`
shrinks that support to `{v}`, so the multiplier has to be scalar. -/
theorem unit_single (hu : IsUnit P) :
    ∃ (v : Vec n) (r : K), r ≠ 0 ∧ P = single v r := by
  obtain ⟨v, hv⟩ := support_nonempty_of_ne_zero hu.ne_zero
  obtain ⟨W, hw⟩ := isUnit_iff_exists_inv.mp hu
  have he : P * (W * single v 1) = single v 1 := by rw [← mul_assoc, hw, one_mul]
  have hs : (P * (W * single v 1)).coeff.support ⊆ P.coeff.support := by
    rw [he, coeff_single, Finsupp.support_single _ one_ne_zero]
    exact Finset.singleton_subset_iff.mpr hv
  obtain ⟨c, hc⟩ := scalar_of_support_subset hu.ne_zero hs
  rw [hc] at he
  have hn : c ≠ 0 := by
    rintro rfl
    rw [single_zero, mul_zero] at he
    exact one_ne_zero (single_eq_zero.mp he.symm)
  refine ⟨v, c⁻¹, inv_ne_zero hn, ?_⟩
  have he' := congrArg (fun X : Laurent K n ↦ X * single 0 c⁻¹) he
  simpa only [mul_assoc, single_mul_single, add_zero, mul_inv_cancel₀ hn, one_mul,
    ← one_def, mul_one] using he'

/-- Associates differ by a translation of the support and a scalar. -/
theorem associated_single (h : Associated P Q) :
    ∃ (v : Vec n) (r : K), r ≠ 0 ∧ Q = single v r * P := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, r, hr, he⟩ := unit_single u.isUnit
  exact ⟨v, r, hr, by rw [← hu, he, mul_comm]⟩

/-- Two normalized associates have the same support translation and the
same scalar, since both have least term `1`. -/
theorem Normal.eq_of_associated (hp : Normal P) (hq : Normal Q) (h : Associated P Q) :
    P = Q := by
  obtain ⟨v, r, hr, he⟩ := associated_single h
  have hv : toLex (0 : Vec n) ≤ toLex v := by
    apply hq.2
    rw [Finsupp.mem_support_iff, he, coeff_single_mul_apply, neg_add_cancel, hp.1, mul_one]
    exact hr
  have hw : toLex (0 : Vec n) ≤ toLex (-v) := by
    apply hp.2
    have h0 : Q.coeff 0 ≠ 0 := hq.1.symm ▸ one_ne_zero
    rw [he, coeff_single_mul_apply, add_zero] at h0
    exact Finsupp.mem_support_iff.mpr (mul_ne_zero_iff.mp h0).2
  rw [toLex_zero, toLex_neg, neg_nonneg] at hw
  have hv0 : v = 0 := toLex.injective (le_antisymm hw hv)
  subst v
  have h1 := hq.1
  rw [he, coeff_single_zero_mul, hp.1, mul_one] at h1
  rw [he, h1, ← one_def, one_mul]

end Schinzel
