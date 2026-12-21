module

public import Schinzel.ToricCornerMap

@[expose] public section

/-!
# Transport of an actual formal root to the graph

Here y is the inner polynomial variable, z the outer one. The square
formed by expansion at the origin, substitution z = yᴮ(1+t), and
expansion at y = 0 commutes. Consequently a formal branch at the
origin gives a sheet with the growth needed by the auxiliary polynomial.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial

variable {K L : Type*} [Field K] [Field L] (ι : K →+* L) {B : ℕ}

def graphSubstitution (B : ℕ) : Polynomial (K[X]) →+* Polynomial (K[X]) :=
  eval₂RingHom C (C (X^B) * (1+X))

def formalSeries (ι : K →+* L) : Polynomial (K[X]) →+* PowerSeries (PowerSeries L) :=
  coeToPowerSeries.ringHom.comp (mapRingHom
    (coeToPowerSeries.ringHom.comp (mapRingHom ι)))

theorem graphSubstitution_C (B : ℕ) (p : K[X]) : graphSubstitution B (C p) = C p :=
  eval₂_C _ _

theorem graphSubstitution_X (B : ℕ) :
    graphSubstitution (K := K) B X = C (X^B) * (1+X) := eval₂_X _ _

theorem formalSeries_X : formalSeries ι X = PowerSeries.X := by
  simp only [formalSeries,RingHom.comp_apply,coe_mapRingHom,map_X,
    coeToPowerSeries.ringHom_apply,coe_X]

theorem formalSeries_C (p : K[X]) :
    formalSeries ι (C p) = PowerSeries.C (↑(p.map ι) : PowerSeries L) := by
  simp only [formalSeries,RingHom.comp_apply,coe_mapRingHom,map_C,
    coeToPowerSeries.ringHom_apply,coe_C]

theorem formalSeries_C_X :
    formalSeries ι (C X) = PowerSeries.C PowerSeries.X := by
  rw [formalSeries_C,map_X,coe_X]

theorem formalSeries_C_C (x : K) :
    formalSeries ι (C (C x)) = PowerSeries.C (PowerSeries.C (ι x)) := by
  rw [formalSeries_C,map_C,coe_C]

theorem graphExpansion_C_X :
    graphExpansion ι (C X) = PowerSeries.X := by
  change (↑((Bivariate.swap (C X)).map (mapRingHom ι)) : PowerSeries (L[X])) = _
  rw [Bivariate.swap_X,map_X,coe_X]

theorem graphExpansion_C_C (x : K) :
    graphExpansion ι (C (C x)) = PowerSeries.C (C (ι x)) := by
  change (↑((Bivariate.swap (C (C x))).map (mapRingHom ι)) : PowerSeries (L[X])) = _
  rw [Bivariate.swap_C_C,map_C,coe_C,coe_mapRingHom,map_C]

variable (hB : 0 < B)

theorem graphExpansion_comp :
    (graphExpansion ι).comp (graphSubstitution B) =
      (cornerMap L hB).comp (formalSeries ι) := by
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun x => ?_) ?_) ?_
  · simp only [RingHom.comp_apply,graphSubstitution_C,graphExpansion_C_C,
      formalSeries_C_C,cornerMap_C,PowerSeries.map_C]
  · simp only [RingHom.comp_apply,graphSubstitution_C,graphExpansion_C_X,
      formalSeries_C_X,cornerMap_C,PowerSeries.map_X]
  · simp only [RingHom.comp_apply,graphSubstitution_X,map_mul,
      map_pow,map_add,map_one,graphExpansion_X,formalSeries_X,cornerMap_X,graphExpansion_C_X]

theorem graphExpansion_root {P : Polynomial (Polynomial (K[X]))}
    {f : PowerSeries (PowerSeries L)} (hf : (P.map (formalSeries ι)).IsRoot f) :
    (P.map (graphSubstitution B)).eval₂ (graphExpansion ι) (cornerMap L hB f) = 0 := by
  rw [eval₂_map,graphExpansion_comp ι hB,← hom_eval₂]
  rw [← eval_map,show (P.map (formalSeries ι)).eval f = 0 from hf,map_zero]

include hB in
theorem exists_graph_root {P : Polynomial (Polynomial (K[X]))}
    (h : ∃ f, (P.map (formalSeries ι)).IsRoot f) :
    ∃ τ : PowerSeries (L[X]), GraphGrowth B 0 τ ∧
      (P.map (graphSubstitution B)).eval₂ (graphExpansion ι) τ = 0 := by
  obtain ⟨f,hf⟩ := h
  exact ⟨cornerMap L hB f,cornerMap_growth hB f,graphExpansion_root ι hB hf⟩

end Schinzel.Toric
