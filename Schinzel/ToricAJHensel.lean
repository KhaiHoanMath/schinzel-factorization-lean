module

public import Schinzel.RamHeightPair

@[expose] public section

/-!
# Coprime factorizations over a power series ring

We lift in the fraction field of the coefficient domain, where the
Sylvester recurrence is already available. Since its determinant is
a unit in the coefficient domain, the pole estimates descend the two
factors coefficient by coefficient. This form of Hensel lifting can
be applied successively in the two local parameters.
-/

namespace Schinzel.Toric.Hensel
open Polynomial

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]

omit [IsDomain R] in
theorem reduce_map (φ : R →+* K) (p : (PowerSeries R)[X]) :
    (p.map (PowerSeries.map φ)).map PowerSeries.constantCoeff =
      (p.map PowerSeries.constantCoeff).map φ := by
  ext j
  rw [coeff_map,coeff_map,coeff_map,coeff_map,← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff]

omit [IsDomain R] in
private theorem descend (φ : R →+* K) (hi : Function.Injective φ) {u : R} (hu : IsUnit u)
    {f : (PowerSeries K)[X]} {p : R[X]} (hf : f.Monic)
    (he : layer (arrange f) 0 = p.map φ)
    (hb : ∀ r, C (φ u ^ (2*r-1)) * layer (arrange f) r ∈ over φ.range) :
    ∃ g : (PowerSeries R)[X], g.Monic ∧ g.map PowerSeries.constantCoeff = p ∧
      g.map (PowerSeries.map φ) = f := by
  have ha : f ∈ lifts (PowerSeries.map φ) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro j
    have h (r : ℕ) : ∃ y, φ y = PowerSeries.coeff r (f.coeff j) := by
      have hm := mem_over.mp (hb r) j
      rw [coeff_C_mul,coeff_layer,← _root_.map_pow] at hm
      obtain ⟨b,hb⟩ := hm
      obtain ⟨v,hv⟩ := (hu.pow (2*r-1)).exists_right_inv
      exact ⟨v*b,by rw [map_mul,hb,← mul_assoc,← _root_.map_mul,mul_comm v,hv,
        map_one,one_mul]⟩
    choose y hy using h
    refine ⟨PowerSeries.mk y,?_⟩
    ext r
    rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,hy]
  obtain ⟨g,hg⟩ := (mem_lifts _).mp ha
  refine ⟨g,monic_of_injective (PowerSeries.map_injective _ hi) (hg.symm ▸ hf),?_,hg⟩
  apply Polynomial.map_injective φ hi
  rw [← reduce_map,hg,← layer_zero,he]

theorem lift_factorization {P : (PowerSeries R)[X]} {p q : R[X]} (hm : P.Monic)
    (hp : p.Monic) (hq : q.Monic) (dp : 0 < p.natDegree) (dq : 0 < q.natDegree)
    (he : P.map PowerSeries.constantCoeff = p*q) (hr : IsUnit (p.resultant q)) :
    ∃ f g : (PowerSeries R)[X], f.Monic ∧ g.Monic ∧ f*g = P ∧
      f.map PowerSeries.constantCoeff = p ∧ g.map PowerSeries.constantCoeff = q := by
  let φ := algebraMap R (FractionRing R)
  have hi : Function.Injective φ := IsFractionRing.injective _ _
  let A := P.map (PowerSeries.map φ)
  have hA : layer (arrange A) 0 = p.map φ * q.map φ := by
    rw [layer_zero,show A = _ from rfl,reduce_map,he,Polynomial.map_mul]
  have hp' : 0 < (p.map φ).natDegree := by rwa [hp.natDegree_map]
  have hq' : 0 < (q.map φ).natDegree := by rwa [hq.natDegree_map]
  have hm' : A.Monic := hm.map _
  have hn : 0 < A.natDegree := by
    rw [← hm'.natDegree_map (PowerSeries.constantCoeff),← layer_zero,hA,
      (hp.map _).natDegree_mul (hq.map _)]
    omega
  have hr' : (p.map φ).resultant (q.map φ) = φ (p.resultant q) := by
    rw [hp.natDegree_map,hq.natDegree_map,resultant_map_map]
  have hd (n : ℕ) := lower_degree hm' hn n
  simp only [hA,(hp.map φ).natDegree_mul (hq.map φ)] at hd
  obtain ⟨F,G,hfg,hf,hg,df,dg⟩ :=
    exists_lift hp' hq' hd hA (hr'.symm ▸ (hr.map φ).ne_zero)
  rw [← hf] at df
  rw [← hg] at dg
  have hmf : (layer F 0).Monic := hf.symm ▸ hp.map φ
  have hmg : (layer G 0).Monic := hg.symm ▸ hq.map φ
  have hprod (r : ℕ) : layer (F*G) r ∈ over φ.range := by
    rw [hfg]
    refine mem_over.mpr fun j => ?_
    unfold A
    rw [coeff_layer,coeff_map,PowerSeries.coeff_map]
    exact RingHom.mem_range_self _ _
  have hf₀ : layer F 0 ∈ over φ.range := by
    rw [hf]; exact mem_over.mpr fun j => by rw [coeff_map]; exact RingHom.mem_range_self _ _
  have hg₀ : layer G 0 ∈ over φ.range := by
    rw [hg]; exact mem_over.mpr fun j => by rw [coeff_map]; exact RingHom.mem_range_self _ _
  have hdiv : divisor F G = φ (p.resultant q) := by rw [divisor,hf,hg,hr']
  have hpol := pole_growth hprod hf₀ hg₀ hmf hmg df dg
  rw [hdiv] at hpol
  obtain ⟨f,hfm,rfl⟩ := monic_preimage hmf df
  obtain ⟨g,hgm,rfl⟩ := monic_preimage hmg dg
  obtain ⟨f',hf',hef,hff⟩ := descend φ hi hr hfm hf (fun r => (hpol r).1)
  obtain ⟨g',hg',heg,hgg⟩ := descend φ hi hr hgm hg (fun r => (hpol r).2)
  refine ⟨f',g',hf',hg',?_,hef,heg⟩
  apply Polynomial.map_injective _ (PowerSeries.map_injective φ hi)
  rw [Polynomial.map_mul,hff,hgg]
  exact arrange_injective ((_root_.map_mul arrange _ _).trans hfg)

end Schinzel.Toric.Hensel
