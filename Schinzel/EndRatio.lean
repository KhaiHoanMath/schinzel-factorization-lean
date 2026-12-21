module

public import Schinzel.TorsionZeros
public import Schinzel.RankOneLaurent

@[expose] public section

/-!
# Endpoint coefficients under removal of torsion factors

Over an algebraic closure the endpoint ratio of the removed factor
is the signed product of its roots with multiplicity. This ratio
therefore has finite order over the original field in any characteristic.
-/

namespace Schinzel
noncomputable section
open Polynomial
open scoped LaurentPolynomial
variable {K : Type*} [Field K]

private lemma product_of_finite_order (l : Multiset K)
    (h : ∀ x ∈ l, IsOfFinOrder x) : IsOfFinOrder l.prod := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [Multiset.prod_cons]
    exact (h x (Multiset.mem_cons_self _ _)).mul
      (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)))

/-- A polynomial whose Laurent image has only torsion roots has constant
coefficient equal to its leading coefficient up to a root of unity. -/
theorem torsion_ratio {t : K[X]} (ht : t.coeff 0 ≠ 0) (h : TorsionOnly t.toLaurent) :
    IsOfFinOrder (t.coeff 0 / t.leadingCoeff) := by
  let ι := algebraMap K (AlgebraicClosure K)
  let T := t.map ι
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hT : T ≠ 0 := Polynomial.map_ne_zero ht0
  have hr : IsOfFinOrder T.roots.prod := by
    apply product_of_finite_order
    intro x hx
    have he : T.eval x = 0 := (Polynomial.mem_roots hT).mp hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [← coeff_zero_eq_eval_zero, show T = t.map ι from rfl, coeff_map] at he
      exact ht (ι.injective (he.trans (map_zero ι).symm))
    obtain ⟨m, hm, hx⟩ := h.root (x := Units.mk0 x hx0) (f := ι)
      (by rw [LaurentPolynomial.eval₂_toLaurent, Units.val_mk0, ← eval_map]; exact he)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
    simpa using congrArg Units.val hx
  have hn : IsOfFinOrder (-1 : AlgebraicClosure K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, neg_one_sq⟩
  have hu : IsOfFinOrder (ι (t.coeff 0 / t.leadingCoeff)) := by
    rw [map_div₀, ← coeff_map, ← leadingCoeff_map_of_injective ι.injective]
    change IsOfFinOrder (T.coeff 0 / T.leadingCoeff)
    rw [(IsAlgClosed.splits T).coeff_zero_eq_leadingCoeff_mul_prod_roots, mul_right_comm,
      mul_div_cancel_right₀ _ (leadingCoeff_ne_zero.mpr hT)]
    exact hn.pow.mul hr
  obtain ⟨m, hm, he⟩ := hu.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ι.injective ?_⟩
  rwa [map_pow, map_one]

/-- The ordinary representative of the core divides that of P. Cancelling
it in the Laurent ring identifies the quotient as a torsion factor. -/
theorem exists_torsion_quotient {P : LaurentPolynomial K} {f g : K[X]}
    (hp : P ≠ 0) (hf : f.coeff 0 ≠ 0) (hg : g.coeff 0 ≠ 0)
    (ha : Associated P g.toLaurent) (hc : Associated (core P) f.toLaurent) :
    ∃ t : K[X], g = f * t ∧ t.coeff 0 ≠ 0 ∧ TorsionOnly t.toLaurent := by
  have hd : f ∣ g := (RankOne.toLaurent_dvd_iff hf).mp
    (hc.symm.dvd.trans ((isCore_core hp).dvd.trans ha.dvd))
  obtain ⟨t, rfl⟩ := hd
  have hmul : (f * t).coeff 0 = f.coeff 0 * t.coeff 0 := map_mul Polynomial.constantCoeff f t
  rw [hmul] at hg
  refine ⟨t, rfl, right_ne_zero_of_mul hg, ?_⟩
  obtain ⟨D, hD, l, hl⟩ := (isCore_core hp).split
  have hn : core P ≠ 0 := left_ne_zero_of_mul (hD.ne_zero_iff.mp hp)
  rw [map_mul] at ha
  have hd' := ((hc.mul_right t.toLaurent).trans (ha.symm.trans hD)).dvd
  exact ⟨l, ((mul_dvd_mul_iff_left hn).mp hd').trans hl⟩

/-- Removing all torsion factors preserves the ratio of the endpoint
coefficients after raising both ratios to one common positive power. -/
theorem core_ratio_pow {P : LaurentPolynomial K} {f g : K[X]}
    (hp : P ≠ 0) (hf : f.coeff 0 ≠ 0) (hg : g.coeff 0 ≠ 0)
    (ha : Associated P g.toLaurent) (hc : Associated (core P) f.toLaurent) :
    ∃ m : ℕ, 0 < m ∧
      (f.coeff 0 / f.leadingCoeff)^m = (g.coeff 0 / g.leadingCoeff)^m := by
  obtain ⟨t, rfl, ht, htor⟩ := exists_torsion_quotient hp hf hg ha hc
  obtain ⟨m, hm, he⟩ := (torsion_ratio ht htor).exists_pow_eq_one
  refine ⟨m, hm, ?_⟩
  have hmul : (f * t).coeff 0 = f.coeff 0 * t.coeff 0 := map_mul Polynomial.constantCoeff f t
  rw [hmul, leadingCoeff_mul, ← div_mul_div_comm, mul_pow, he, mul_one]

end
end Schinzel
