module

public import Schinzel.RamHeightDivisor
public import Schinzel.ToricScaleRoots

@[expose] public section

/-!
# Recovering the regularity of a lifted factor from its sheets

Over an extension where the equation splits, it suffices to test
integrality of the individual sheets. A fixed scalar clearing every
sheet also gives a bound independent of transverse order.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial Hensel

variable {K E : Type*} [Field K] [Field E]
  {P : Polynomial (Polynomial (K[X]))} {F G : GraphFactor K}

def graphPoly (P : Polynomial (Polynomial (K[X]))) (φ : FractionRing K[X] →+* E) :
    (PowerSeries E)[X] :=
  P.map (coeToPowerSeries.ringHom.comp (mapRingHom (φ.comp (algebraMap _ _))))

theorem LiftedPair.graph_dvd (h : LiftedPair P F G) (φ : FractionRing K[X] →+* E) :
    ∃ f : (PowerSeries E)[X], f.Monic ∧ f ∣ graphPoly P φ ∧ graphPoly P φ ≠ 0 ∧
    ∀ r j, PowerSeries.coeff r (f.coeff j) = φ ((layer F r).coeff j) := by
  obtain ⟨f,hf,rfl⟩ := monic_preimage h.monic₁ h.lower₁
  obtain ⟨g,hg,rfl⟩ := monic_preimage h.monic₂ h.lower₂
  let η := PowerSeries.map φ
  have hp : graphPoly P φ = f.map η * g.map η := by
    rw [← Polynomial.map_mul]
    ext i r
    have he := h.eq r i
    rw [← _root_.map_mul,coeff_layer] at he
    rw [graphPoly,coeff_map,coeff_map,RingHom.comp_apply,coeToPowerSeries.ringHom_apply,
      coeff_coe,coe_mapRingHom,coeff_map,RingHom.comp_apply]
    unfold η
    rw [PowerSeries.coeff_map,he]
  rw [hp]
  exact ⟨_,hf.map η,dvd_mul_right _ _,((hf.map η).mul (hg.map η)).ne_zero,
    fun r j => by unfold η; rw [coeff_map,PowerSeries.coeff_map,coeff_layer]⟩

private def integralSeries (R : Subring E) : Subring (PowerSeries E) where
  carrier := {x | ∀ i, PowerSeries.coeff i x ∈ R}
  zero_mem' := by intro i; simp
  one_mem' := by intro i; rw [PowerSeries.coeff_one]; split <;> simp
  add_mem' := by intro x y hx hy i; rw [map_add]; exact add_mem (hx i) (hy i)
  neg_mem' := by intro x hx i; rw [map_neg]; exact neg_mem (hx i)
  mul_mem' := by
    intro x y hx hy i
    rw [PowerSeries.coeff_mul]
    exact R.sum_mem fun k _ => mul_mem (hx k.1) (hy k.2)

theorem split_integral_coeff (R : Subring E) {f : (PowerSeries E)[X]}
    (hm : f.Monic) (hs : f.Splits)
    (hr : ∀ x, f.IsRoot x → ∀ i, PowerSeries.coeff i x ∈ R) (r j : ℕ) :
    PowerSeries.coeff r (f.coeff j) ∈ R := by
  suffices f ∈ lifts (integralSeries R).subtype by
    obtain ⟨x,hx⟩ := (lifts_iff_coeff_lifts _).mp this j
    rw [← hx]
    exact x.property r
  rw [hs.eq_prod_roots_of_monic hm]
  refine Multiset.prod_induction (fun g => g ∈ lifts (integralSeries R).subtype) _
    (fun _ _ => mul_mem) (one_mem _) ?_
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp ha
  have hx' : x ∈ integralSeries R := hr x ((mem_roots hm.ne_zero).mp hx)
  exact (mem_lifts _).mpr ⟨X - C (⟨x,hx'⟩ : integralSeries R),by rw [Polynomial.map_sub,map_C,map_X]; rfl⟩

theorem LiftedPair.integral (h : LiftedPair P F G) (φ : FractionRing K[X] →+* E)
    (R : Subring E) (hs : (graphPoly P φ).Splits)
    (hr : ∀ x, (graphPoly P φ).IsRoot x → ∀ i, PowerSeries.coeff i x ∈ R) (r j : ℕ) :
    φ ((layer F r).coeff j) ∈ R := by
  obtain ⟨f,hm,hd,hn,he⟩ := h.graph_dvd φ
  rw [← he]
  exact split_integral_coeff R hm (hs.of_dvd hn hd) (fun x hx => hr x (hx.dvd hd)) r j

theorem LiftedPair.scaled_integral (h : LiftedPair P F G)
    (φ : FractionRing K[X] →+* E) (R : Subring E) (m : E) (hm : m ∈ R) (hn : m ≠ 0)
    (hs : (graphPoly P φ).Splits)
    (hr : ∀ x, (graphPoly P φ).IsRoot x → ∀ i, m * PowerSeries.coeff i x ∈ R) :
    ∃ d : ℕ, ∀ r j, m^d * φ ((layer F r).coeff j) ∈ R := by
  obtain ⟨f,hf,hd,hp,he⟩ := h.graph_dvd φ
  have hu : IsUnit (PowerSeries.C m) := (isUnit_iff_ne_zero.mpr hn).map _
  have hm' := (monic_scaleRoots_iff (PowerSeries.C m)).mpr hf
  have hs' := (hs.of_dvd hp hd).scaleRoots (PowerSeries.C m)
  have hr' : ∀ x, (f.scaleRoots (PowerSeries.C m)).IsRoot x →
      ∀ i, PowerSeries.coeff i x ∈ R := by
    intro x hx i
    have hx' := (mem_roots hm'.ne_zero).mpr hx
    rw [roots_scaleRoots _ hu] at hx'
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx'
    rw [PowerSeries.coeff_C_mul]
    exact hr y (((mem_roots hf.ne_zero).mp hy).dvd hd) i
  refine ⟨f.natDegree,fun r j => ?_⟩
  have hmem := split_integral_coeff R hm' hs' hr' r j
  rw [coeff_scaleRoots,← _root_.map_pow,PowerSeries.coeff_mul_C,he,mul_comm] at hmem
  have ht := R.mul_mem (R.pow_mem hm (f.natDegree - (f.natDegree-j))) hmem
  rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel (Nat.sub_le _ _)] at ht

private theorem integral_factors (R : Subring E) {p : (PowerSeries E)[X]}
    (hr : ∀ f : (PowerSeries E)[X], f.Monic → Irreducible f → f ∣ p →
      ∀ r j, PowerSeries.coeff r (f.coeff j) ∈ R)
    (f : (PowerSeries E)[X]) (hf : f.Monic) (hd : f ∣ p) :
    f ∈ lifts (integralSeries R).subtype := by
  induction f using WellFounded.induction (measure (fun t : (PowerSeries E)[X] => t.natDegree)).wf with
  | h f ih =>
  by_cases ho : f = 1
  · rw [ho]; exact one_mem _
  by_cases hi : Irreducible f
  · apply (lifts_iff_coeff_lifts _).mpr
    exact fun j => ⟨⟨f.coeff j,fun i => hr f hf hi hd i j⟩,rfl⟩
  rw [hf.irreducible_iff_natDegree] at hi
  have hh := not_forall.mp (fun h => hi ⟨ho,h⟩)
  push Not at hh
  obtain ⟨a,b,ha,hb,he,hda,hdb⟩ := hh
  have hdeg := congrArg natDegree he
  rw [ha.natDegree_mul hb] at hdeg
  have hd' : a*b ∣ p := he.symm ▸ hd
  rw [← he]
  exact mul_mem (ih a (show a.natDegree < f.natDegree by omega) ha ((dvd_mul_right _ _).trans hd'))
    (ih b (show b.natDegree < f.natDegree by omega) hb ((dvd_mul_left _ _).trans hd'))

theorem integral_factors_coeff (R : Subring E) {p : (PowerSeries E)[X]}
    (hr : ∀ f : (PowerSeries E)[X], f.Monic → Irreducible f → f ∣ p →
      ∀ r j, PowerSeries.coeff r (f.coeff j) ∈ R)
    (f : (PowerSeries E)[X]) (hf : f.Monic) (hd : f ∣ p) (r j : ℕ) :
    PowerSeries.coeff r (f.coeff j) ∈ R := by
  obtain ⟨x,hx⟩ := (lifts_iff_coeff_lifts _).mp (integral_factors R hr f hf hd) j
  rw [← hx]
  exact x.property r

theorem LiftedPair.integral_of_irreducible (h : LiftedPair P F G)
    (φ : FractionRing K[X] →+* E) (R : Subring E)
    (hr : ∀ f : (PowerSeries E)[X], f.Monic → Irreducible f → f ∣ graphPoly P φ →
      ∀ r j, PowerSeries.coeff r (f.coeff j) ∈ R) (r j : ℕ) :
    φ ((layer F r).coeff j) ∈ R := by
  obtain ⟨f,hf,hd,_,he⟩ := h.graph_dvd φ
  rw [← he]
  exact integral_factors_coeff R hr f hf hd r j

end Schinzel.Toric
