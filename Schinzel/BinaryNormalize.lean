module

public import Schinzel.CoverLaurentPull
public import Schinzel.Normal

@[expose] public section

/-!
# From a Laurent polynomial to a plane equation

Translate the support by the lower left corner of its bounding rectangle.
The corner need not lie in the support. The two sides meeting there each
contain a support point, so the resulting polynomial has no coordinate
factor. Its degrees are bounded by the two side lengths.
-/

namespace Schinzel
open Polynomial
open scoped Matrix

variable {K : Type*} [Field K] {P : Laurent K 2} {a : Vec 2}

/-- The order of the coordinates is (outer, inner). -/
theorem bivariateLaurent_coeff (F : Polynomial (K[X])) (i j : ℕ) :
    (bivariateLaurent F).coeff ![(i : ℤ), (j : ℤ)] = (F.coeff i).coeff j := by
  induction F using Polynomial.induction_on' with
  | add _ _ hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg]
  | monomial s f =>
    induction f using Polynomial.induction_on' with
    | add _ _ hf hg =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg]
    | monomial r c =>
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, bivariateLaurent_monomial,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, coeff_C_mul_X_pow]
      by_cases his : i = s <;> simp [his, eq_comm]

private theorem binary_recover {v : Vec 2} (hv : a ≤ v) :
    ![((v 0 - a 0).toNat : ℤ), ((v 1 - a 1).toNat : ℤ)] + a = v := by
  funext i
  have h (j : Fin 2) : ((v j - a j).toNat : ℤ) + a j = v j := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hv j)), sub_add_cancel]
  fin_cases i
  · exact h 0
  · exact h 1

/-- Shift by the negative of a coordinatewise lower bound a. -/
noncomputable def binaryShift (P : Laurent K 2) (a : Vec 2) : Polynomial (K[X]) :=
  ∑ v ∈ P.coeff.support, C (C (P.coeff v) * X^(v 1 - a 1).toNat) * X^(v 0 - a 0).toNat

theorem binaryShift_eq (ha : ∀ v ∈ P.coeff.support, a ≤ v) :
    bivariateLaurent (binaryShift P a) * AddMonoidAlgebra.single a 1 = P := by
  rw [binaryShift, map_sum, Finset.sum_mul]
  refine Eq.trans ?_ (AddMonoidAlgebra.sum_coeff_single P)
  apply Finset.sum_congr rfl
  intro v hv
  rw [bivariateLaurent_monomial, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  exact binary_recover (ha v hv)

theorem binaryShift_coeff (ha : ∀ v ∈ P.coeff.support, a ≤ v) (i j : ℕ) :
    ((binaryShift P a).coeff i).coeff j = P.coeff (![(i : ℤ), (j : ℤ)] + a) := by
  rw [← bivariateLaurent_coeff]
  conv => rhs; rw [← binaryShift_eq ha, AddMonoidAlgebra.coeff_mul_single_add, mul_one]

theorem binaryShift_coeff_of_mem (ha : ∀ v ∈ P.coeff.support, a ≤ v)
    {v : Vec 2} (hv : v ∈ P.coeff.support) :
    ((binaryShift P a).coeff (v 0 - a 0).toNat).coeff (v 1 - a 1).toNat = P.coeff v := by
  rw [binaryShift_coeff ha, binary_recover (ha v hv)]

/-- Any nonzero Laurent polynomial admits an associated polynomial in
two variables with no coordinate factor and with the same width bounds. -/
theorem binary_normalize_bounds (hp : P ≠ 0) {L N : ℕ}
    (h : ∀ v ∈ P.coeff.support, ∀ w ∈ P.coeff.support,
      (v 0 - w 0).natAbs ≤ N ∧ (v 1 - w 1).natAbs ≤ L) :
    ∃ F : Polynomial (K[X]), Associated (bivariateLaurent F) P ∧ F.coeff 0 ≠ 0 ∧
      ¬ C X ∣ F ∧ (FullRank P → 0 < F.natDegree) ∧ F.natDegree ≤ N ∧ ∀ i, (F.coeff i).natDegree ≤ L := by
  have hne := Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_eq_zero.not.mpr hp)
  obtain ⟨s, hs, hsmin⟩ := Finset.exists_min_image _ (fun v : Vec 2 => v 0) hne
  obtain ⟨t, ht, htmin⟩ := Finset.exists_min_image _ (fun v : Vec 2 => v 1) hne
  let a : Vec 2 := ![s 0, t 1]
  have ha (v : Vec 2) (hv : v ∈ P.coeff.support) : a ≤ v := by
    intro i
    fin_cases i
    · exact hsmin v hv
    · exact htmin v hv
  let F := binaryShift P a
  have hc (v : Vec 2) (hv : v ∈ P.coeff.support) :
      (F.coeff (v 0 - s 0).toNat).coeff (v 1 - t 1).toNat ≠ 0 := by
    change ((binaryShift P a).coeff (v 0 - a 0).toNat).coeff (v 1 - a 1).toNat ≠ 0
    rw [binaryShift_coeff_of_mem ha hv]
    exact Finsupp.mem_support_iff.mp hv
  have hbox (i j : ℕ) (hc : (F.coeff i).coeff j ≠ 0) : i ≤ N ∧ j ≤ L := by
    unfold F at hc
    rw [binaryShift_coeff ha] at hc
    have hm := Finsupp.mem_support_iff.mpr hc
    have hi : (((i : ℤ) + s 0) - s 0).natAbs ≤ N := (h _ hm _ hs).1
    have hj : (((j : ℤ) + t 1) - t 1).natAbs ≤ L := (h _ hm _ ht).2
    simpa using And.intro hi hj
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · conv => rhs; rw [← binaryShift_eq ha]
    exact associated_mul_unit_right _ _ (monomial_unit _ one_ne_zero)
  · have h₀ := hc s hs
    rw [sub_self, Int.toNat_zero] at h₀
    intro he
    exact h₀ (by rw [he, coeff_zero])
  · intro hd
    have h₀ := hc t ht
    rw [sub_self, Int.toNat_zero] at h₀
    exact h₀ (X_dvd_iff.mp ((C_dvd_iff_dvd_coeff _ _).mp hd _))
  · intro hr
    let ℓ : Vec 2 →+ ℤ := ⟨⟨fun v => v 0, rfl⟩, fun _ _ => rfl⟩
    have hℓ : ℓ ≠ 0 := fun he => one_ne_zero (DFunLike.congr_fun he ![1, 0])
    obtain ⟨v, hv, w, hw, hvw⟩ := hr ℓ hℓ
    by_contra! hzero
    have he (x : Vec 2) (hx : x ∈ P.coeff.support) : ℓ x = s 0 := by
      have hle := le_natDegree_of_ne_zero (show F.coeff (x 0 - s 0).toNat ≠ 0 from
        fun he => hc x hx (by rw [he, coeff_zero]))
      have hmin : s 0 ≤ x 0 := hsmin x hx
      change x 0 = s 0
      omega
    exact hvw ((he _ hv).trans (he _ hw).symm)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    ext j
    rw [coeff_zero]
    exact by_contra fun hn => hi.not_ge (hbox i j hn).1
  · intro i
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    exact by_contra fun hn => hj.not_ge (hbox i j hn).2

/-- A full-rank Laurent polynomial admits an associated polynomial in
two variables with no coordinate factor and with the same width bounds. -/
theorem binary_normalize (hr : FullRank P) (hp : P ≠ 0) {L N : ℕ}
    (h : ∀ v ∈ P.coeff.support, ∀ w ∈ P.coeff.support,
      (v 0 - w 0).natAbs ≤ N ∧ (v 1 - w 1).natAbs ≤ L) :
    ∃ F : Polynomial (K[X]), Associated (bivariateLaurent F) P ∧ F.coeff 0 ≠ 0 ∧
      ¬ C X ∣ F ∧ 0 < F.natDegree ∧ F.natDegree ≤ N ∧ ∀ i, (F.coeff i).natDegree ≤ L := by
  obtain ⟨F,he,h0,hx,hd,hb,hw⟩ := binary_normalize_bounds hp h
  exact ⟨F,he,h0,hx,hd hr,hb,hw⟩

end Schinzel
