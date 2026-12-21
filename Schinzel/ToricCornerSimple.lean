module

public import Schinzel.ToricCornerRoot
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Henselian

@[expose] public section

/-!
# The unramified case of the corner construction

A simple root over the corner lifts first in the inner variable and
then in the outer variable. This argument needs no ramified power
map, and it suffices for one of the roots to be simple.
-/

namespace Schinzel.Toric
open Polynomial

section Hensel

variable {R : Type*} [CommRing R]

private theorem reduce_eval (p : Polynomial (PowerSeries R)) (x : PowerSeries R) :
    PowerSeries.constantCoeff (p.eval x) =
      (p.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff x) := by
  rw [eval_map,eval₂_at_apply]

theorem simpleSeriesLift {p : Polynomial (PowerSeries R)} (hm : p.Monic)
    {x : R} (hx : (p.map PowerSeries.constantCoeff).IsRoot x)
    (hd : IsUnit ((p.map PowerSeries.constantCoeff).derivative.eval x)) :
    ∃ y, p.IsRoot y ∧ PowerSeries.constantCoeff y = x ∧ IsUnit (p.derivative.eval y) := by
  let I := Ideal.span ({PowerSeries.X} : Set (PowerSeries R))
  have hv : p.eval (PowerSeries.C x) ∈ I := by
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,reduce_eval,PowerSeries.constantCoeff_C]
    exact hx
  have hu : IsUnit (p.derivative.eval (PowerSeries.C x)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,reduce_eval,PowerSeries.constantCoeff_C,
      ← derivative_map]
    exact hd
  obtain ⟨y,hy,hc⟩ := HenselianRing.is_henselian (I := I) p hm (PowerSeries.C x)
    hv (hu.map _)
  rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,
    sub_eq_zero] at hc
  refine ⟨y,hy,hc,?_⟩
  rw [PowerSeries.isUnit_iff_constantCoeff,reduce_eval,hc,← derivative_map]
  exact hd

end Hensel

variable {K L : Type*} [Field K] [Field L] {B : ℕ}
  {P : Polynomial (Polynomial (K[X]))} (ι : K →+* L)

/-- The fibre over the corner y = z = 0. -/
noncomputable def cornerFibre (ι : K →+* L) (P : Polynomial (Polynomial (K[X]))) : L[X] :=
  ((P.map (formalSeries ι)).map PowerSeries.constantCoeff).map PowerSeries.constantCoeff

theorem formal_root_of_simple (hm : P.Monic) {x : L}
    (hx : (cornerFibre ι P).IsRoot x) (hd : (cornerFibre ι P).derivative.eval x ≠ 0) :
    ∃ f, (P.map (formalSeries ι)).IsRoot f ∧
      PowerSeries.constantCoeff (PowerSeries.constantCoeff f) = x := by
  obtain ⟨y,hy,he,hdy⟩ := simpleSeriesLift ((hm.map (formalSeries ι)).map PowerSeries.constantCoeff)
    hx (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨f,hf,hc,_⟩ := simpleSeriesLift (hm.map (formalSeries ι)) hy hdy
  exact ⟨f,hf,by rw [hc,he]⟩

theorem graph_root_of_simple (hB : 0 < B) (hm : P.Monic) {x : L}
    (hx : (cornerFibre ι P).IsRoot x) (hd : (cornerFibre ι P).derivative.eval x ≠ 0) :
    ∃ τ : PowerSeries (L[X]), GraphGrowth B 0 τ ∧
      (P.map (graphSubstitution B)).eval₂ (graphExpansion ι) τ = 0 := by
  obtain ⟨f,hf,_⟩ := formal_root_of_simple ι hm hx hd
  exact exists_graph_root ι hB ⟨f,hf⟩

end Schinzel.Toric
