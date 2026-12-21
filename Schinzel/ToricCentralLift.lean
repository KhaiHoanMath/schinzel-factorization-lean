module

public import Schinzel.ToricLocalInputs
public import Schinzel.ToricCentralGraph
public import Schinzel.ToricScaleRoots
public import Schinzel.RamHeightPair

@[expose] public section

/-!
# Lifting a splitting on the graph

The central fibre of any ordinary model is a scalar change of the
given specialization. A nonzero discriminant makes its factors
coprime. The coefficient recurrence then lifts a proper splitting.
-/

namespace Schinzel.Toric
open Polynomial Hensel

variable {K : Type*} [Field K] [CharZero K] {q : Polynomial (Laurent K 2)}
    {P : Polynomial (Polynomial (K[X]))} {B : ℕ}

theorem OrdinaryModel.lifted (hm : q.Monic) (hd : 2 ≤ q.natDegree)
    (hn : spec (slope B) (branch q) ≠ 0) (h : OrdinaryModel q P)
    (hs : ¬ Irreducible (q.map (lineField (slope B)))) :
    ∃ F G : GraphFactor K, LiftedPair (P.map (graphSubstitution B)) F G ∧
      0 < (layer F 0).natDegree ∧ (layer F 0).natDegree < (P.map (graphSubstitution B)).natDegree ∧
      0 < (layer G 0).natDegree ∧ (layer G 0).natDegree < (P.map (graphSubstitution B)).natDegree := by
  have hd' := h.natDegree
  obtain ⟨hp,m,hu,he⟩ := h
  have hne := (hu.map (lineField (slope B))).ne_zero
  have hl : lineField (slope B) q.leadingCoeff ≠ 0 := by rw [hm.leadingCoeff,map_one]; exact one_ne_zero
  apply Hensel.exists_lifted_pair (hp.map _) (by rw [hp.natDegree_map,hd']; exact hd)
  · rw [central_graph,he,map_scaleRoots _ _ _ hl,scaled_irreducible_iff hne]
    exact hs
  · rw [central_graph,he,map_scaleRoots _ _ _ hl]
    exact scaled_separable (central_separable hm hd hn) hne

end Schinzel.Toric
