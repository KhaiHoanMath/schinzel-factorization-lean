module

public import Schinzel.ToricModels
public import Schinzel.ToricCornerChange
public import Schinzel.ToricChange

@[expose] public section

/-!
# Irreducibility of the graph model over the new function field

Root scaling is a multiplicative equivalence over the function field.
The inverse change t = z/yᴮ − 1 then shows that the substitution
cannot introduce a proper factor.
-/

namespace Schinzel.Toric
open Polynomial

variable {K : Type*} [Field K] {q : Polynomial (Laurent K 2)}
  {P : Polynomial (Polynomial (K[X]))} {m : Laurent K 2}

theorem graph_model_irreducible (B : ℕ) (hm : m ≠ 0)
    (h : P.map cornerBase = q.scaleRoots m)
    (hi : Irreducible (q.map (algebraMap _ (FractionRing (Laurent K 2))))) :
    Irreducible ((P.map (graphSubstitution B)).map
      (algebraMap _ (FractionRing (Polynomial (K[X]))))) := by
  rw [graph_model_map h B]
  exact irreducible_graphField_scaleRoots B hi hm

theorem OrdinaryModel.graph_irreducible (h : OrdinaryModel q P) (B : ℕ)
    (hi : Irreducible (q.map (algebraMap _ (FractionRing (Laurent K 2))))) :
    Irreducible ((P.map (graphSubstitution B)).map
      (algebraMap _ (FractionRing (Polynomial (K[X]))))) := by
  obtain ⟨_,m,hm,he⟩ := h
  exact graph_model_irreducible B hm.ne_zero he hi

end Schinzel.Toric
