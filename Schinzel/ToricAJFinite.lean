module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsSepClosed

@[expose] public section

/-!
# A finite field of coefficients for all algebraic branches

To distinguish two different roots, choose a coefficient at which
they differ. Adjoin the corresponding coefficients for all ordered
pairs of roots. Any automorphism fixing this finite extension must
fix each root and therefore all its coefficients.
-/

namespace Schinzel.Toric
open Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [IsGalois K E]
  {p : Polynomial (PowerSeries K)} {y : PowerSeries E}

private theorem finite_field_range {ι : Type*} [Finite ι] (f : ι → E) :
    ∃ F : IntermediateField K E, FiniteDimensional K F ∧ ∀ i, f i ∈ F := by
  refine ⟨IntermediateField.adjoin K (Set.range f),?_,?_⟩
  · apply IntermediateField.finiteDimensional_adjoin
    exact fun x _ => Algebra.IsIntegral.isIntegral x
  · intro i
    exact IntermediateField.subset_adjoin K _ ⟨i,rfl⟩

private theorem finite_separation (T : Finset (PowerSeries E)) :
    ∃ F : IntermediateField K E, FiniteDimensional K F ∧
      ∀ y ∈ T, ∀ z ∈ T, ∃ i, PowerSeries.coeff i y ∈ F ∧
        (PowerSeries.coeff i z = PowerSeries.coeff i y → z = y) := by
  classical
  have hex (y z : PowerSeries E) :
      ∃ i, PowerSeries.coeff i z = PowerSeries.coeff i y → z = y := by
    by_contra! h
    exact (h 0).2 (by ext j; exact (h j).1)
  choose i hi using hex
  let f : T × T → E := fun w => PowerSeries.coeff (i w.1.val w.2.val) w.1.val
  obtain ⟨F,hF,h⟩ := finite_field_range (K := K) f
  refine ⟨F,hF,?_⟩
  intro y hy z hz
  exact ⟨i y z,h (⟨y,hy⟩,⟨z,hz⟩),hi y z⟩

theorem roots_series_finite (hm : p.Monic) :
    ∃ F : IntermediateField K E, FiniteDimensional K F ∧
      ∀ y, (p.map (PowerSeries.map (algebraMap K E))).IsRoot y →
        ∀ i, PowerSeries.coeff i y ∈ F := by
  classical
  let q := p.map (PowerSeries.map (algebraMap K E))
  let T := q.roots.toFinset
  obtain ⟨F,hF,hT⟩ := finite_separation (K := K) T
  refine ⟨F,hF,?_⟩
  intro y hy j
  rw [← InfiniteGalois.fixedField_fixingSubgroup F,IntermediateField.mem_fixedField_iff]
  intro σ hσ
  let z := PowerSeries.map σ.toRingEquiv.toRingHom y
  have hc : σ.toRingEquiv.toRingHom.comp (algebraMap K E) = algebraMap K E :=
    RingHom.ext fun a => σ.commutes a
  have hz : q.IsRoot z := by
    have h := hy.map (PowerSeries.map σ.toRingEquiv.toRingHom)
    rw [map_map,← PowerSeries.map_comp,hc] at h
    exact h
  have mem {x} (hx : q.IsRoot x) : x ∈ T :=
    Multiset.mem_toFinset.mpr ((mem_roots (hm.map _).ne_zero).mpr hx)
  obtain ⟨n,hmem,hn⟩ := hT _ (mem hy) _ (mem hz)
  have he : z = y := hn (by
    unfold z
    rw [PowerSeries.coeff_map]
    exact (F.mem_fixingSubgroup_iff σ).mp hσ _ hmem)
  exact (PowerSeries.coeff_map σ.toRingEquiv.toRingHom j y).symm.trans
    (congrArg (PowerSeries.coeff j) he)

theorem series_finite (hm : p.Monic)
    (hy : (p.map (PowerSeries.map (algebraMap K E))).IsRoot y) :
    ∃ F : IntermediateField K E, FiniteDimensional K F ∧ ∀ i, PowerSeries.coeff i y ∈ F := by
  obtain ⟨F,hF,h⟩ := roots_series_finite (E := E) hm
  exact ⟨F,hF,h y hy⟩

omit [IsGalois K E] in
private theorem in_series_range (F : IntermediateField K E)
    (h : ∀ i, PowerSeries.coeff i y ∈ F) :
    y ∈ (PowerSeries.map (algebraMap F E)).range := by
  refine ⟨PowerSeries.mk (fun i => ⟨PowerSeries.coeff i y,h i⟩),?_⟩
  ext i
  rw [PowerSeries.coeff_map,PowerSeries.coeff_mk]
  rfl

theorem series_finite_lift (hm : p.Monic)
    (hy : (p.map (PowerSeries.map (algebraMap K E))).IsRoot y) :
    ∃ F : IntermediateField K E, FiniteDimensional K F ∧
      ∃ z : PowerSeries F, PowerSeries.map (algebraMap F E) z = y ∧
        (p.map (PowerSeries.map (algebraMap K F))).IsRoot z := by
  obtain ⟨F,hF,h⟩ := series_finite hm hy
  obtain ⟨z,rfl⟩ := in_series_range F h
  refine ⟨F,hF,z,rfl,Polynomial.IsRoot.of_map ?_
    (PowerSeries.map_injective _ (algebraMap F E).injective)⟩
  rwa [map_map,← PowerSeries.map_comp,← IsScalarTower.algebraMap_eq]

theorem series_finite_split (hm : p.Monic)
    (hs : (p.map (PowerSeries.map (algebraMap K E))).Splits) :
    ∃ G : IntermediateField K E, FiniteDimensional K G ∧
      (p.map (PowerSeries.map (algebraMap K G))).Splits := by
  obtain ⟨F,hF,h⟩ := roots_series_finite (E := E) hm
  refine ⟨F,hF,Polynomial.Splits.of_splits_map_of_injective
    (PowerSeries.map_injective _ (algebraMap F E).injective) ?_ ?_⟩
  · rwa [map_map,← PowerSeries.map_comp,← IsScalarTower.algebraMap_eq]
  · rw [map_map,← PowerSeries.map_comp,← IsScalarTower.algebraMap_eq]
    intro y hy
    exact in_series_range F (h y ((mem_roots (hm.map _).ne_zero).mp hy))

end Schinzel.Toric
