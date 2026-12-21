module

public import Schinzel.ToricAJInput

@[expose] public section

/-!
# Uniqueness of a root with prescribed reduction

When the derivative resultant survives reduction, two roots with
the same residue agree. Factoring out just one linear factor gives
the argument over a domain, with no completeness assumption.
-/

namespace Schinzel.Toric
open Polynomial

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]

lemma root_eq_of_residue (φ : R →+* S) {p : R[X]} (hp : p.Monic)
    (hr : φ (p.resultant p.derivative) ≠ 0) {x y : R}
    (hx : p.IsRoot x) (hy : p.IsRoot y) (he : φ x = φ y) : x = y := by
  have hd : p.natDegree ≠ 0 := by
    intro h
    rw [hp.natDegree_eq_zero.mp h,IsRoot.def,eval_one] at hx
    exact one_ne_zero hx
  by_contra h
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hx
  have hqy : q.eval y = 0 := by
    rw [IsRoot.def,hq,eval_mul,eval_sub,eval_X,eval_C] at hy
    exact (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr (Ne.symm h))
  have hdx : p.derivative.eval x = q.eval x := by
    rw [hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  have hq0 : φ (q.eval x) = 0 := by
    rw [← eval_map_apply,he,eval_map_apply,hqy,map_zero]
  obtain ⟨a,b,_,_,hab⟩ := exists_mul_add_mul_eq_C_resultant p p.derivative
    le_rfl le_rfl (Or.inl hd)
  have hv := congrArg (fun F => φ (eval x F)) hab
  simp only [eval_add,eval_mul,eval_C,show p.eval x = 0 from hx,hdx,zero_mul,zero_add,
    map_mul,hq0] at hv
  exact hr hv.symm

end Schinzel.Toric
