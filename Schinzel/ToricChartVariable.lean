module

public import Schinzel.ToricFreeStable
public import Schinzel.IntermediateSurface

@[expose] public section

/-!
# A restriction over the field of the free coordinate

Specialization of the remaining coordinates to a line factors through
the two-variable chart. Test irreducibility there by the same monic
descent used for the partial power substitution.
-/

namespace Schinzel.Toric
open Polynomial Matrix

variable {K : Type*} [Field K] {s : ℕ}

theorem chart_free_line (K : Type*) [Field K] (w : Vec (s+1)) (i : Fin (s+1)) :
    (lineField (w ∘ i.succAbove)).comp (freeMap (K := K) i) =
      (innerFraction.comp (freeMap (s := 1) 1)).comp (chartPull (columnChart w i)) := by
  apply RingHom.ext
  intro F
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single v x =>
    rw [RingHom.comp_apply, RingHom.comp_apply, lineField, RingHom.comp_apply,
      RingHom.comp_apply, freeMap_single, chartPull_single, chartPull_single,
      columnChart_exp, freeMap_single]
    have hv : (v ∘ i.succAbove) ᵥ* lineMatrix (w ∘ i.succAbove) =
        ![dotProduct (v ∘ i.succAbove) (w ∘ i.succAbove), v i] ∘
          (1 : Fin 2).succAbove := by
      ext j
      fin_cases j
      rfl
    rw [hv]
    rfl

theorem chart_irreducible {w : Vec (s+1)} {i : Fin (s+1)}
    {p : Polynomial (Laurent K (s+1))} (hm : p.Monic)
    (hi : Irreducible ((p.map (freeMap i)).map (lineField (w ∘ i.succAbove)))) :
    Irreducible ((p.map (chartPull (columnChart w i))).map
      (algebraMap _ (FractionRing (Laurent K 2)))) := by
  rw [Polynomial.map_map,chart_free_line,← Polynomial.map_map] at hi
  exact monic_field_test (hm.map _) hi

theorem chart_irreducible_power {w : Vec (s+1)} {i : Fin (s+1)} {j : ℕ}
    {p : Polynomial (Laurent K (s+1))} (hm : p.Monic)
    (hi : Irreducible (((p.map (pull (scale (s+1) j))).map (freeMap i)).map
      (lineField (w ∘ i.succAbove)))) :
    Irreducible ((p.map (chartPull (columnChart w i))).map (powerField K 2 j)) := by
  let U := columnChart w i
  have he : (pull (scale 2 j)).comp (chartPull U) =
      (chartPull U).comp (pull (K := K) (scale (s+1) j)) := by
    apply RingHom.ext
    intro x
    change chartPull (scale 2 j) (chartPull U x) =
      chartPull U (chartPull (scale (s+1) j) x)
    rw [← chartPull_mul,← chartPull_mul,scale,scale,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  rw [powerField,← Polynomial.map_map,
    Polynomial.map_map (chartPull (K := K) (columnChart w i)) (pull (scale 2 j)),he,
    ← Polynomial.map_map]
  exact chart_irreducible (hm.map _) hi

end Schinzel.Toric
