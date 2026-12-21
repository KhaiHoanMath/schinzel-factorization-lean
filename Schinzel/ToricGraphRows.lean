module

public import Schinzel.ToricGraphTruncate

@[expose] public section

/-!
# Taking the transverse series of a local sheet

A series in y with polynomial coefficients in t embeds in the
two-variable series ring by collecting the coefficients of t.
This operation detects exact divisibility by powers of t before we
pass to any fraction field.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial Finset

variable {K L : Type*} [Field K] [Field L]

def graphRows (L : Type*) [Field L] :
    PowerSeries (L[X]) →+* PowerSeries (PowerSeries L) where
  toFun f := PowerSeries.mk fun j => PowerSeries.mk fun m =>
    (PowerSeries.coeff m f).coeff j
  map_zero' := by ext j m : 2; simp
  map_one' := by
    ext j m : 2
    simp only [PowerSeries.coeff_mk,PowerSeries.coeff_one]
    split_ifs <;> simp_all [coeff_one]
  map_add' := by
    intro f g
    ext j m : 2
    simp only [PowerSeries.coeff_mk,map_add,coeff_add]
  map_mul' := by
    intro f g
    ext j m : 2
    simp only [PowerSeries.coeff_mk,PowerSeries.coeff_mul,finsetSum_coeff,coeff_mul,map_sum]
    rw [sum_comm]

theorem graphRows_coeff (f : PowerSeries (L[X])) (j m : ℕ) :
    PowerSeries.coeff m (PowerSeries.coeff j (graphRows L f)) =
      (PowerSeries.coeff m f).coeff j := by
  simp only [graphRows,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,PowerSeries.coeff_mk]

theorem graphRows_reflect (f : PowerSeries (L[X])) (R : ℕ)
    (h : PowerSeries.X^R ∣ graphRows L f) : PowerSeries.C X ^ R ∣ f := by
  have hd (m : ℕ) : X^R ∣ PowerSeries.coeff m f := by
    refine X_pow_dvd_iff.mpr fun j hj => ?_
    rw [← graphRows_coeff,PowerSeries.X_pow_dvd_iff.mp h _ hj,map_zero]
  choose g hg using hd
  refine ⟨PowerSeries.mk g,?_⟩
  ext m : 1
  rw [← map_pow,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk,hg]


abbrev SeriesFrac (L : Type*) [Field L] := FractionRing (PowerSeries L)

def graphFrac (L : Type*) [Field L] :
    PowerSeries (L[X]) →+* PowerSeries (SeriesFrac L) :=
  (PowerSeries.map (algebraMap (PowerSeries L) (SeriesFrac L))).comp (graphRows L)

def graphBase (ι : K →+* L) : K[X] →+* SeriesFrac L :=
  (algebraMap (PowerSeries L) (SeriesFrac L)).comp
    (coeToPowerSeries.ringHom.comp (mapRingHom ι))

theorem graphBase_injective (ι : K →+* L) : Function.Injective (graphBase ι) := by
  intro x y h
  have he := IsFractionRing.injective (PowerSeries L) (SeriesFrac L) h
  ext m
  apply ι.injective
  change (↑(x.map ι) : PowerSeries L) = ↑(y.map ι) at he
  simpa only [coeff_coe,coeff_map] using congrArg (PowerSeries.coeff m) he

def graphEmbedding (ι : K →+* L) : FractionRing K[X] →+* SeriesFrac L :=
  IsFractionRing.lift (graphBase_injective ι)

theorem graphEmbedding_base (ι : K →+* L) (x : K[X]) :
    graphEmbedding ι (algebraMap K[X] (FractionRing K[X]) x) = graphBase ι x := by
  rw [graphEmbedding,IsFractionRing.lift_algebraMap]

theorem graphFrac_coeff (ι : K →+* L) (f : Polynomial (K[X])) (j : ℕ) :
    PowerSeries.coeff j (graphFrac L (graphExpansion ι f)) = graphBase ι (f.coeff j) := by
  rw [graphFrac,RingHom.comp_apply,PowerSeries.coeff_map,graphBase,RingHom.comp_apply]
  apply congrArg (algebraMap (PowerSeries L) (SeriesFrac L))
  ext m : 1
  rw [graphRows_coeff,graphExpansion_coeff]
  change _ = PowerSeries.coeff m (↑((f.coeff j).map ι) : PowerSeries L)
  rw [coeff_coe,coeff_map]

theorem graphFrac_reflect (f : PowerSeries (L[X])) (R : ℕ)
    (h : PowerSeries.X^R ∣ graphFrac L f) : PowerSeries.C X ^ R ∣ f := by
  apply graphRows_reflect
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro j hj
  have he := PowerSeries.X_pow_dvd_iff.mp h j hj
  rw [graphFrac,RingHom.comp_apply,PowerSeries.coeff_map] at he
  exact (map_eq_zero_iff _ (IsFractionRing.injective (PowerSeries L) (SeriesFrac L))).mp he

end Schinzel.Toric
