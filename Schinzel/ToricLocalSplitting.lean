module

public import Schinzel.ToricCornerSupport

@[expose] public section

/-!
# Local splitting with an unramified transverse parameter

The criterion here concerns an arbitrary monic polynomial over K[y,t].
Its derivative resultant has the same y-support after setting t = 0.
Thus at zero the resultant is a power of y times a unit. The analogous
statement at infinity follows by clearing the denominators in 1/y.
No reference to the graph, the global cover, or any of its factors
occurs in the splitting property.
-/

namespace Schinzel.Toric
open Polynomial

universe u

/-- Two local splitting assertions with one ramified variable.
The support condition is imposed on the derivative resultant. -/
def TwoEndSplitting (K : Type u) [Field K] : Prop :=
  ∀ P : Polynomial (Polynomial (K[X])), P.Monic → 2 ≤ P.natDegree →
    P.resultant P.derivative ≠ 0 → PreservesSupport (P.resultant P.derivative) →
      SplitAtZero P ∧ SplitAtInfinity P

variable {K : Type u} [Field K] [CharZero K]

theorem TwoEndSplitting.ordered (h : TwoEndSplitting K) : OrderedSplitting K := by
  intro P B hB hm hd ho hn
  unfold branch at ho hn
  rw [derivative_map,natDegree_map_eq_of_injective cornerBase_injective,
    natDegree_map_eq_of_injective cornerBase_injective,resultant_map_map] at ho hn
  have he :
      (P.map (graphSubstitution B)).resultant (P.map (graphSubstitution B)).derivative =
        graphSubstitution B (P.resultant P.derivative) := by
    rw [natDegree_derivative,natDegree_derivative,hm.natDegree_map,derivative_map,
      resultant_map_map]
  have hi : Function.Injective (graphSubstitution (K := K) B) := by
    intro p q hpq
    have heq := congrArg (graphExpansion (RingHom.id K)) hpq
    change ((graphExpansion (RingHom.id K)).comp (graphSubstitution B)) p =
      ((graphExpansion (RingHom.id K)).comp (graphSubstitution B)) q at heq
    rw [graphExpansion_comp _ hB,RingHom.comp_apply,RingHom.comp_apply] at heq
    have h' := cornerMap_injective hB heq
    ext i j
    have hh := congrArg (fun r => PowerSeries.coeff j (PowerSeries.coeff i r)) h'
    simpa only [formalSeries,RingHom.comp_apply,coeToPowerSeries.ringHom_apply,
      coe_mapRingHom,coeff_coe,coeff_map,RingHom.id_apply] using hh
  refine h _ (hm.map _) (hd.trans_eq (hm.natDegree_map _).symm) ?_ ?_
  · rw [he,map_ne_zero_iff _ hi]
    exact fun e => hn (by rw [e,map_zero])
  · rw [he]
    exact graph_preserves_support hB ho

theorem TwoEndSplitting.regularity (h : TwoEndSplitting K) : EndRegularity K :=
  h.ordered.regularity

end Schinzel.Toric
