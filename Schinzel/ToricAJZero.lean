module

public import Schinzel.ToricAJParameter
public import Schinzel.ToricAJInput
public import Schinzel.ToricAJRoots
public import Schinzel.ToricEndSplitting
public import Schinzel.IntermediateVerticalTransfer

@[expose] public section

/-!
# The origin from the one-axis Abhyankar–Jung theorem

The substitution y = r^m embeds the rational function field into
the fraction field of L[[r]]. Its centre is y = 0. The unramified
transverse parameter t is unchanged, so all coefficients of the roots
in the resulting t-series are integral at that centre.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial
universe u

variable {K L E : Type*} [Field K] [Field L] [Field E]
    {m : ℕ} (ι : K →+* L) (hm : m ≠ 0)

private theorem parameter_map (i : PowerSeries L →+* E) (φ : FractionRing K[X] →+* E)
    (hφ : ∀ p : K[X], φ (algebraMap _ _ p) = i (parameter ι hm p)) :
    (PowerSeries.map i).comp
      ((PowerSeries.map (PowerSeries.expand m hm).toRingHom).comp (formalSeries ι)) =
      coeToPowerSeries.ringHom.comp (mapRingHom (φ.comp (algebraMap _ _))) := by
  refine Polynomial.ringHom_ext (fun p => ?_) ?_
  · simp only [RingHom.comp_apply,formalSeries_C,PowerSeries.map_C,
      coeToPowerSeries.ringHom_apply,coe_mapRingHom,map_C,coe_C,hφ]
    rfl
  · simp only [RingHom.comp_apply,formalSeries_X,PowerSeries.map_X,
      coeToPowerSeries.ringHom_apply,coe_mapRingHom,map_X,coe_X]

private theorem parameter_place (i : PowerSeries L →+* E) (hi : Function.Injective i)
    (φ : FractionRing K[X] →+* E)
    (hφ : ∀ p : K[X], φ (algebraMap _ _ p) = i (parameter ι hm p)) (p : K[X]) :
    ∃ h : φ (algebraMap K[X] _ p) ∈ i.range,
      aeval (0 : AlgebraicClosure K) p ≠ 0 ↔ IsUnit (⟨_,h⟩ : i.range) := by
  refine ⟨⟨_,(hφ p).symm⟩,?_⟩
  rw [aeval_def,eval₂_at_zero,map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective,
    ← parameter_unit ι hm]
  have he : i.rangeRestrict (parameter ι hm p) =
      (⟨_,show φ (algebraMap K[X] _ p) ∈ i.range from ⟨_,(hφ p).symm⟩⟩ : i.range) :=
    Subtype.ext (hφ p).symm
  rw [← he]
  refine ⟨fun hu => hu.map _,fun hu => ?_⟩
  obtain ⟨⟨z,y,hy⟩,hz⟩ := hu.exists_right_inv
  refine isUnit_iff_exists_inv.mpr ⟨y,hi ?_⟩
  rw [map_mul,map_one,hy]
  exact congrArg Subtype.val hz

theorem splitAtZero_of_vertical {K : Type u} [Field K] [CharZero K]
    (h : VerticalAJ (AlgebraicClosure K)) {P : Polynomial (Polynomial (K[X]))}
    (hm : P.Monic) (_hd : 2 ≤ P.natDegree)
    (hz : ∃ a u, IsUnit u ∧ localSeries (RingHom.id K) (P.resultant P.derivative) =
      MvPowerSeries.monomial (seriesIndex a 0) 1 * u) : SplitAtZero P := by
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  obtain ⟨m,hm',hs⟩ := h (P.map (formalSeries ι)) (hm.map _) (vertical_transfer ι P hz)
  let E := FractionRing (PowerSeries L)
  let i := algebraMap (PowerSeries L) E
  have hi : Function.Injective i := IsFractionRing.injective _ _
  have hinj : Function.Injective (i.comp (parameter ι hm')) :=
    hi.comp (parameter_injective ι hm')
  let φ : FractionRing K[X] →+* E := IsFractionRing.lift hinj
  have hφ (p : K[X]) : φ (algebraMap _ _ p) = i (parameter ι hm' p) :=
    IsFractionRing.lift_algebraMap hinj p
  let Q := (P.map (formalSeries ι)).map (PowerSeries.map (PowerSeries.expand m hm').toRingHom)
  have he : Q.map (PowerSeries.map i) = graphPoly P φ := by
    unfold Q graphPoly
    rw [Polynomial.map_map,Polynomial.map_map]
    exact congrArg (fun f => P.map f) (parameter_map ι hm' i φ hφ)
  refine ⟨E,_,φ,i.range, parameter_place ι hm' i hi φ hφ,?_⟩
  rw [← he]
  exact ⟨hs.map _,fun _ hx => integral_roots_of_split i ((hm.map _).map _) hs hx⟩

end Schinzel.Toric
