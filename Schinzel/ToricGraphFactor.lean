module

public import Schinzel.ToricGraphRoot
public import Schinzel.RamHeightPreimage
public import Schinzel.ToricSheetDenominator

@[expose] public section

/-!
# The branch lies on a lifted factor

In the iterated series field the product of the two lifted factors
agrees coefficient by coefficient with the original polynomial.
Evaluating at the branch therefore selects one of the two factors.
-/

namespace Schinzel.Toric
open Polynomial Hensel

variable {K L : Type*} [Field K] [Field L] {P : Polynomial (Polynomial (K[X]))}
    {ι : K →+* L} {τ : PowerSeries (L[X])} {F G : GraphFactor K}

theorem lifted_formal_root (h : LiftedPair P F G) (hr : P.eval₂ (graphExpansion ι) τ = 0) :
    FormalFactorRoot ι F τ ∨ FormalFactorRoot ι G τ := by
  obtain ⟨f,hf,rfl⟩ := monic_preimage h.monic₁ h.lower₁
  obtain ⟨g,hg,rfl⟩ := monic_preimage h.monic₂ h.lower₂
  let η := PowerSeries.map (graphEmbedding ι)
  have hp : (f*g).map η = P.map ((graphFrac L).comp (graphExpansion ι)) := by
    ext i r
    rw [coeff_map,coeff_map,RingHom.comp_apply,graphFrac_coeff]
    have he := h.eq r i
    rw [← _root_.map_mul,coeff_layer] at he
    unfold η
    rw [PowerSeries.coeff_map,he,graphEmbedding_base]
  have hz : f.eval₂ η (graphFrac L τ) * g.eval₂ η (graphFrac L τ) = 0 := by
    rw [← eval₂_mul,← eval_map,hp,eval_map,← hom_eval₂,hr,map_zero]
  exact (mul_eq_zero.mp hz).imp (formal_root_of_eval hf) (formal_root_of_eval hg)

end Schinzel.Toric
