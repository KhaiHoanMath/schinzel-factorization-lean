module

public import Schinzel.RankOne
public import Schinzel.Laurent
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

@[expose] public section

/-!
# The rank-one theorem in the Laurent polynomial ring

We work directly in `K[T,T⁻¹]`. Localizing at `X` preserves the irreducible
factors with nonzero constant term. A negative exponent reverses the ordinary
polynomial up to an explicit unit. Thus the two ordinary-polynomial lists
apply to all Laurent representatives without any monicity assumption.
-/

noncomputable section

namespace Schinzel.RankOne

open Polynomial UniqueFactorizationMonoid
open LaurentPolynomial hiding C

variable {K : Type*} [Field K]

/-- The ring homomorphism `T ↦ T^a` on the one-dimensional torus. -/
def power (a : ℤ) : LaurentPolynomial K →+* LaurentPolynomial K :=
  AddMonoidAlgebra.mapDomainRingHom K (AddMonoidHom.mulLeft a)

@[simp] lemma power_T (a k : ℤ) : power a (T k : LaurentPolynomial K) = T (a * k) :=
  AddMonoidAlgebra.mapDomain_single

@[simp] lemma power_C (a : ℤ) (c : K) :
    power a (LaurentPolynomial.C c) = LaurentPolynomial.C c := by
  change AddMonoidAlgebra.mapDomain (AddMonoidHom.mulLeft a)
    (.single 0 c) = AddMonoidAlgebra.single 0 c
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

lemma power_mul (a b : ℤ) (P : LaurentPolynomial K) :
    power b (power a P) = power (a * b) P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single k c =>
    rw [single_eq_C_mul_T, map_mul, map_mul, power_C, power_C, power_T, power_T,
      map_mul, power_C, power_T, ← mul_assoc, mul_comm b a]

lemma power_invert (a : ℤ) (P : LaurentPolynomial K) :
    power a (invert P) = power (-a) P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single k c =>
    rw [single_eq_C_mul_T, map_mul, invert_C, invert_T,
      map_mul, map_mul, power_C, power_C, power_T, power_T, mul_neg, neg_mul]

lemma power_nat (n : ℕ) (f : K[X]) :
    power (n : ℤ) (toLaurent f) = toLaurent (expand K n f) := by
  induction f using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial k c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      toLaurent_C_mul_X_pow, toLaurent_C_mul_X_pow, map_mul,
      power_C, power_T, Nat.cast_mul, mul_comm (n : ℤ)]

/-- Clearing the Laurent monomial in a substitution gives precisely the
polynomial used by the signed factorization theorem. -/
lemma power_associated_signed (a : ℤ) (f : K[X]) :
    Associated (power a (toLaurent f)) (toLaurent (signedExpand a f)) := by
  rw [signedExpand, ← power_nat]
  by_cases ha : a < 0
  · rw [ite_eq_left ha, toLaurent_reverse, map_mul, power_invert,
      show -(a.natAbs : ℤ) = a by omega]
    exact associated_mul_unit_right _ _ ((isUnit_T _).map _)
  · rw [ite_eq_right ha, Int.natAbs_of_nonneg (le_of_not_gt ha)]

/-- Away from the factor `X`, divisibility of ordinary polynomials can be
tested after inverting `X`. -/
theorem toLaurent_dvd_iff {f g : K[X]} (h0 : f.coeff 0 ≠ 0) :
    toLaurent f ∣ toLaurent g ↔ f ∣ g := by
  refine ⟨?_, _root_.map_dvd toLaurent⟩
  intro h
  let φ := IsLocalization.toLocalizationMap (.powers (X : K[X])) (LaurentPolynomial K)
  obtain ⟨_, ⟨n, rfl⟩, hd⟩ := (φ.map_dvd_map (m₁ := f) (m₂ := g)).mp h
  have hc : IsCoprime f X :=
    ((irreducible_X.isCoprime_or_dvd f).resolve_right (mt X_dvd_iff.mp h0)).symm
  exact hc.pow_right.dvd_of_dvd_mul_left hd

theorem toLaurent_irreducible {f : K[X]} (hf : Irreducible f)
    (h0 : f.coeff 0 ≠ 0) : Irreducible (toLaurent f) := by
  let φ := IsLocalization.toLocalizationMap (.powers (X : K[X])) (LaurentPolynomial K)
  apply Prime.irreducible
  apply φ.map_prime hf.prime (toLaurent_ne_zero.mpr hf.ne_zero)
  intro hu
  have hd : toLaurent f ∣ toLaurent 1 := hu.dvd
  exact hf.not_isUnit (isUnit_iff_dvd_one.mpr ((toLaurent_dvd_iff h0).mp hd))

/-- An irreducible Laurent polynomial is associated to an ordinary
irreducible polynomial having nonzero constant coefficient. -/
theorem ordinary_representative {P : LaurentPolynomial K} (hP : Irreducible P) :
    ∃ f : K[X], Irreducible f ∧ f.coeff 0 ≠ 0 ∧ Associated P (toLaurent f) := by
  obtain ⟨n, g, hg⟩ := exists_T_pow P
  have hPg : Associated P (toLaurent g) := by
    rw [hg]
    exact associated_mul_unit_right _ _ (isUnit_T _)
  let φ := IsLocalization.toLocalizationMap (.powers (X : K[X])) (LaurentPolynomial K)
  obtain ⟨u, f, hu, hf, hgf⟩ :=
    φ.eq_isUnit_map_mul_irreducible_of_irreducible_map (m := g) (hPg.irreducible hP)
  have hPf : Associated P (toLaurent f) := by
    rw [hgf, map_mul] at hPg
    exact hPg.trans (associated_unit_mul_left _ _ hu)
  refine ⟨f, hf, ?_, hPf⟩
  intro hzero
  have hd := _root_.map_dvd toLaurent (irreducible_X.dvd_symm hf (X_dvd_iff.mpr hzero))
  rw [toLaurent_X] at hd
  exact (hPf.irreducible hP).not_isUnit (isUnit_of_dvd_unit hd (isUnit_T _))

theorem ordinary_nontorsion {P : LaurentPolynomial K} {f : K[X]}
    (hPf : Associated P (toLaurent f))
    (ht : ∀ m : ℕ, 0 < m → ¬P ∣ T (m : ℤ) - 1) : NonTorsion f := by
  intro m hm hd
  have h := _root_.map_dvd toLaurent hd
  rw [map_sub, toLaurent_X_pow, map_one] at h
  exact ht m hm (hPf.dvd_iff_dvd_left.mpr h)

private lemma factor_const_ne {f p : K[X]} (h : f.coeff 0 ≠ 0) (hd : p ∣ f) :
    p.coeff 0 ≠ 0 :=
  fun he ↦ h (X_dvd_iff.mp ((X_dvd_iff.mpr he).trans hd))

/-- Localizing an induced ordinary factorization preserves both irreducibility
and nonassociation. -/
theorem Induces.laurent_factorization [DecidableEq K] {f g : K[X]} {b : ℕ}
    (h : Induces f g b) (hb : 0 < b) :
    ∃ l : List (LaurentPolynomial K), Associated (toLaurent f) l.prod ∧
      (∀ Q ∈ l, Irreducible Q ∧ Irreducible (power (b : ℤ) Q) ∧
        ∀ m : ℕ, 0 < m → IsCoprime (power (b : ℤ) Q) (T (m : ℤ) - 1)) ∧
      l.Pairwise (fun Q R ↦ ¬Associated (power (b : ℤ) Q) (power (b : ℤ) R)) := by
  have h0 : f.coeff 0 ≠ 0 := by
    rw [← expand_constant hb, h.specializes]
    exact h.constant_ne
  have hf : f ≠ 0 := fun he ↦ h0 (by simp [he])
  let l := (normalizedFactors f).toList
  have hmem : ∀ p ∈ l, Irreducible (expand K b p) ∧ (expand K b p).Monic ∧
      expand K b p ∣ g := by
    intro p hp
    apply (Polynomial.mem_normalizedFactors_iff h.nonzero).mp
    rw [h.factors]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_toList.mp hp)
  refine ⟨l.map toLaurent, ?_, ?_, ?_⟩
  · rw [← map_list_prod]
    dsimp only [l]
    rw [Multiset.prod_toList]
    exact (prod_normalizedFactors hf).symm.map _
  · intro Q hQ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hQ
    obtain ⟨hi, _, hd⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp
      (Multiset.mem_toList.mp hp)
    obtain ⟨hi', _, hd'⟩ := hmem p hp
    rw [power_nat]
    refine ⟨toLaurent_irreducible hi (factor_const_ne h0 hd),
      toLaurent_irreducible hi' (factor_const_ne h.constant_ne hd'), ?_⟩
    intro m hm
    have hc := ((h.torsion_free m hm).of_isCoprime_of_dvd_left hd').map toLaurent
    rwa [map_sub, toLaurent_X_pow, map_one] at hc
  · have hnodup : (l.map (expand K b)).Nodup := by
      rw [← Multiset.coe_nodup, ← Multiset.map_coe, Multiset.coe_toList, ← h.factors]
      exact h.distinct
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hnodup
    intro p q hp hq hne hass
    rw [power_nat, power_nat] at hass
    obtain ⟨_, hmp, hdp⟩ := hmem p hp
    obtain ⟨_, hmq, hdq⟩ := hmem q hq
    apply hne
    exact eq_of_monic_of_associated hmp hmq (dvd_dvd_iff_associated.mp
      ⟨(toLaurent_dvd_iff (factor_const_ne h.constant_ne hdp)).mp hass.dvd,
        (toLaurent_dvd_iff (factor_const_ne h.constant_ne hdq)).mp hass.symm.dvd⟩)

/-- Theorem A for an arbitrary irreducible Laurent polynomial in one variable
over a number field. The same finite set of signed isogenies works for all
nonzero exponents. Both factorizations are given up to Laurent units. -/
theorem laurent_theoremA [NumberField K] {P : LaurentPolynomial K} (hP : Irreducible P)
    (ht : ∀ m : ℕ, 0 < m → ¬P ∣ T (m : ℤ) - 1) :
    ∃ U : Finset ℤ, (∀ u ∈ U, u ≠ 0) ∧ ∀ a : ℤ, a ≠ 0 →
      power a P ≠ 0 ∧ ∃ u ∈ U, ∃ b : ℤ, 0 < b ∧ a = u * b ∧
      ∃ l : List (LaurentPolynomial K),
        Associated (power u P) l.prod ∧
        Associated (power a P) (l.map (power b)).prod ∧
        (∀ Q ∈ l, Irreducible Q ∧ Irreducible (power b Q) ∧
          ∀ m : ℕ, 0 < m → IsCoprime (power b Q) (T (m : ℤ) - 1)) ∧
        l.Pairwise (fun Q R ↦ ¬Associated (power b Q) (power b R)) := by
  classical
  obtain ⟨f, hf, h0, hPf⟩ := ordinary_representative hP
  obtain ⟨U, hU, h⟩ := theoremA hf h0 (ordinary_nontorsion hPf ht)
  refine ⟨U, hU, fun a ha ↦ ?_⟩
  obtain ⟨u, hu, b, hb, he, hi⟩ := h a ha
  obtain ⟨l, hl, hp, hd⟩ := hi.laurent_factorization hb
  have hass (k : ℤ) : Associated (power k P) (toLaurent (signedExpand k f)) :=
    (hPf.map (power k)).trans (power_associated_signed k f)
  have hL := (hass u).trans hl
  refine ⟨(hass a).ne_zero_iff.mpr (toLaurent_ne_zero.mpr hi.nonzero),
    u, hu, (b : ℤ), by exact_mod_cast hb, he, l, hL, ?_, hp, hd⟩
  rw [he, ← power_mul, ← map_list_prod]
  exact hL.map _

end Schinzel.RankOne

