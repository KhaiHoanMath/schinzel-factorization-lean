module

public import Schinzel.CoverRootHeight
public import Schinzel.RamHeightTorus
public import Schinzel.WittAbsoluteHeight

@[expose] public section

/-!
# Embeddings of the critical points

The determinant bound is computed in a common field. For ramification
one must retain the discriminant of each point's own residue field.
We transport just the two coordinate heights through the embedding.
-/

namespace Schinzel
open Height Module NumberField Real Witt.ArithmeticPlaces

variable {K L ι : Type*} [Field K] [Field L]

/-- The absolute height is unchanged under any embedding of number fields. -/
theorem pointHeight_map [NumberField K] [NumberField L] (e : K →+* L) (x : K) :
    pointHeight (e x) = pointHeight x := by
  let _ := e.toAlgebra
  have h := Witt.LineAtlas.height_map L ![x,1]
  have he : (fun i => algebraMap K L (![x,1] i)) = ![e x,1] := by
    funext i
    fin_cases i
    · rfl
    · exact map_one e
  rw [he, ← logHeight₁_eq_logHeight, ← logHeight₁_eq_logHeight] at h
  exact h

namespace Critical

variable {s : Finset ι} {a b : ι → ℤ} {d : ι → ℚ} {T S : K}

theorem Centre.map_rat [CharZero K] [CharZero L]
    (h : Centre s a b (fun i => algebraMap ℚ K (d i)) T S) (e : K →+* L) :
    Centre s a b (fun i => algebraMap ℚ L (d i)) (e T) (e S) := by
  refine ⟨(map_ne_zero e).mpr h.nonzero_t,(map_ne_zero e).mpr h.nonzero_s,?_,?_,?_⟩
  · simpa only [map_sum,map_mul,map_zpow₀,eq_ratCast,map_ratCast,map_zero] using
      congrArg e h.on_curve
  · simpa only [map_sum,map_mul,map_zpow₀,eq_ratCast,map_ratCast,map_intCast,map_zero] using
      congrArg e h.critical
  · simpa only [map_sum,map_mul,map_zpow₀,eq_ratCast,map_ratCast,map_intCast] using
      (map_ne_zero e).mpr h.transverse

theorem root_cost [NumberField K] : logRootDiscr K = log (rootDiscr K) := by
  simp only [log_rootDiscr,logRootDiscr,degree,Nat.cast_natAbs,Int.cast_abs]

end Critical
end Schinzel
