module

public import Schinzel.ToricChangeBase

@[expose] public section

/-!
# The inverse substitution on polynomial functions

The inverse sends t to z y^(-B) - 1. The images still lie in the
Laurent ring. Composing with the change of variables gives the
canonical inclusion of the polynomial ring in its fraction field.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial AddMonoidAlgebra

variable {K : Type*} [Field K]

def graphReturn (K : Type*) [Field K] (B : ℕ) :
    Polynomial (K[X]) →+* Laurent K 2 :=
  eval₂RingHom (eval₂RingHom singleZeroRingHom (single ![1,0] 1))
    (single ![-(B:ℤ),1] 1 - 1)

theorem graphReturn_const (B : ℕ) (r : K) :
    graphReturn K B (C (C r)) = single 0 r := by
  simp only [graphReturn,coe_eval₂RingHom,eval₂_C]
  rfl

theorem graphReturn_y (K : Type*) [Field K] (B : ℕ) :
    graphReturn K B (C X) = single ![1,0] 1 := by
  simp only [graphReturn,coe_eval₂RingHom,eval₂_C,eval₂_X]

theorem graphReturn_t (K : Type*) [Field K] (B : ℕ) :
    graphReturn K B X = single ![-(B:ℤ),1] 1 - 1 := by
  simp only [graphReturn,coe_eval₂RingHom,eval₂_X]

theorem graphReturn_z (K : Type*) [Field K] (B : ℕ) :
    graphReturn K B (C X ^ B * (1+X)) = single ![0,1] 1 := by
  rw [map_mul,map_pow,graphReturn_y,map_add,map_one,graphReturn_t,add_sub_cancel,
    AddMonoidAlgebra.single_pow,single_mul_single,one_pow,one_mul]
  have he : B • (![1,0] : Vec 2) + ![-(B:ℤ),1] = ![0,1] := by
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    funext i
    fin_cases i <;> simp
  rw [he]

theorem graph_return_identity (K : Type*) [Field K] (B : ℕ) :
    (graphField K B).comp (graphReturn K B) =
      algebraMap (Polynomial (K[X])) (GraphField K) := by
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun x ↦ ?_) ?_) ?_
  · simp [RingHom.comp_apply,graphReturn_const,graphField_single]
  · simp [RingHom.comp_apply,graphReturn_y,graphField_single]
  · rw [RingHom.comp_apply,graphReturn_t,map_sub,map_one,graphField_single]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one, map_one, one_mul,
      zpow_neg,zpow_natCast,zpow_one,map_mul,map_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero B (graph_y_ne K)),map_add]
    ring

theorem graphReturn_injective (K : Type*) [Field K] (B : ℕ) :
    Function.Injective (graphReturn K B) := by
  have h : Function.Injective ((graphField K B).comp (graphReturn K B)) := by
    rw [graph_return_identity]
    exact IsFractionRing.injective _ _
  exact fun _ _ e ↦ h (congrArg (graphField K B) e)

end Schinzel.Toric
