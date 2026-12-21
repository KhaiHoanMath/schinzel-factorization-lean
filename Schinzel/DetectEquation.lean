module

public import Schinzel.DetectStrip

@[expose] public section

/-!
# One auxiliary equation for all the torsion roots of a factor

The powers used in the product are independent of the factor.
Multiplicity is supplied by the original sparse polynomial, before
the restriction to a subtorus. This point is essential when the
factor has many more terms than the equation from which it came.
-/
namespace Schinzel
open LaurentPolynomial Matrix Module
open scoped Polynomial Matrix
variable {K : Type*} [Field K] [NumberField K] {r n D k : ℕ}
    {R : Laurent K r} {J : Laurent K n} {U : Rect n r} {d : Vec r}

omit [NumberField K] in
theorem generic_chartPull (h : chartPull U J ≠ 0)
    (hw : ∀ u ∈ (chartPull U J).coeff.support,
      ∀ v ∈ (chartPull U J).coeff.support, radius (u-v) ≤ D)
    (hd : NoShortRelation D d) : spec (U *ᵥ d) J ≠ 0 := by
  rw [← spec_chartPull]
  apply spec_ne_zero h
  intro v hv hn
  obtain ⟨x,hx,hxy⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hxy
  exact hd _ hn (fun i => (inBox_radius _ i).trans (hw x hx y hy))

theorem test_auxiliary_equation (hi : Irreducible R) (hv : Visible R) (hd : R ∣ chartPull U J)
    (hR : R ∈ window K r (D^2)) (hne : spec (U *ᵥ d) J ≠ 0)
    {f : K[X]} (hf : f.coeff 0 ≠ 0) (he : Associated f.toLaurent (spec d R))
    (ht : TorsionOnly (spec d R))
    (hD : 0 < D) (hm : J.coeff.support.card ≤ D) (hk : k ≤ D) (hkd : 2^k ≤ D)
    (hb : finrank ℚ K * f.natDegree < D^k) :
    ∃ G ∈ window K r (D^(2 * (finrank ℚ K).factorial + 4)),
      ¬ R ∣ G ∧ f.toLaurent ∣ spec d G := by
  obtain ⟨S,hc,hp,hs⟩ := test_primes hD k
  let e := J.coeff.support.card - 1
  let P := ∏ p ∈ S, testPower R p
  have hprime : ∀ p ∈ S, p.Prime := fun p h => (hp p h).1
  have hh : ∀ p ∈ S, p ≤ D^2 := fun p h =>
    (hp p h).2.2.trans ((Nat.mul_le_mul_right _ hkd).trans_eq (sq _).symm)
  refine ⟨P^e, testPower_product_window hR hh (hc.trans_le hk) ((Nat.sub_le ..).trans hm),
    testPower_product_avoids hi hv hprime e, ?_⟩
  have hdiv := he.dvd.trans (_root_.map_dvd (spec d) hd)
  rw [spec_chartPull] at hdiv
  rw [map_pow]
  exact spec_sparse_radical hne hdiv
    (testPower_product_zero (fun e => hf (by rw [e,Polynomial.coeff_zero])) he ht hprime hs hb)

end Schinzel
