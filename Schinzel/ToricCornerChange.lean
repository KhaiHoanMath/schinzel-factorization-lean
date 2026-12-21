module

public import Schinzel.ToricCornerBase
public import Schinzel.ToricChangeBase

@[expose] public section

/-!
# Compatibility of the two graph substitutions

Extending a corner polynomial to the torus and then substituting
z = yᴮ(1+t) agrees with ordinary polynomial substitution, followed
by the inclusion into the function field.
-/

namespace Schinzel.Toric
open Polynomial Matrix
open scoped Matrix

variable {K : Type*} [Field K]

theorem graphField_comp_cornerBase (B : ℕ) :
    (graphField K B).comp cornerBase =
      (algebraMap (Polynomial (K[X])) (GraphField K)).comp (graphSubstitution B) := by
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun x => ?_) ?_) ?_
  · rw [RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,
      cornerBase_C_C,graphField_single,graphSubstitution_C]
    simp
  · rw [RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,
      cornerBase_C_X,graphField_single,graphSubstitution_C]
    simp
  · rw [RingHom.comp_apply,RingHom.comp_apply,cornerBase_X,graphField_single,graphSubstitution_X]
    simp

theorem graph_model_map {q : Polynomial (Laurent K 2)}
    {P : Polynomial (Polynomial (K[X]))} {m : Laurent K 2}
    (h : P.map cornerBase = q.scaleRoots m) (B : ℕ) :
    (P.map (graphSubstitution B)).map (algebraMap _ (GraphField K)) =
      (q.scaleRoots m).map (graphField K B) := by
  rw [← h,Polynomial.map_map,Polynomial.map_map,graphField_comp_cornerBase]

end Schinzel.Toric
