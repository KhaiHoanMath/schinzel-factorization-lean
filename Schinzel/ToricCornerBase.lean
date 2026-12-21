module

public import Schinzel.ToricCornerRoot
public import Schinzel.FibreConverse

@[expose] public section

/-!
# Polynomial coordinates of the torus at the chosen corner

Use (y,z) in this order for Laurent exponents. The inner polynomial
variable is y and the outer variable is z, the coordinate changed by
the graph substitution.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial Matrix
open scoped Matrix

variable {K : Type*} [Field K]

def cornerBase : Polynomial (K[X]) →+* Laurent K 2 :=
  bivariateLaurent.comp Bivariate.swap.toRingEquiv.toRingHom

theorem cornerBase_apply (p : Polynomial (K[X])) :
    cornerBase p = bivariateLaurent (Bivariate.swap p) := by
  simp only [cornerBase,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom,AlgEquiv.coe_toRingEquiv]

theorem cornerBase_injective : Function.Injective (cornerBase (K := K)) :=
  fun p q h => Bivariate.swap.injective (bivariateLaurent_injective
    ((cornerBase_apply p).symm.trans (h.trans (cornerBase_apply q))))

theorem cornerBase_X :
    cornerBase (K := K) X = AddMonoidAlgebra.single ![0,1] 1 := by
  rw [cornerBase_apply,Bivariate.swap_Y]
  simpa using bivariateLaurent_monomial 1 0 (1:K)

theorem cornerBase_C_X :
    cornerBase (K := K) (C X) = AddMonoidAlgebra.single ![1,0] 1 := by
  rw [cornerBase_apply,Bivariate.swap_X]
  simpa using bivariateLaurent_monomial 0 1 (1:K)

theorem cornerBase_C_C (x : K) :
    cornerBase (C (C x)) = AddMonoidAlgebra.single ![0,0] x := by
  rw [cornerBase_apply,Bivariate.swap_C_C]
  simpa using bivariateLaurent_monomial 0 0 x

theorem cornerBase_monomial (i j : ℕ) (x : K) :
    cornerBase (monomial j (monomial i x)) = AddMonoidAlgebra.single ![(i:ℤ),(j:ℤ)] x := by
  rw [cornerBase_apply,Bivariate.swap_monomial_monomial,← C_mul_X_pow_eq_monomial,
    ← C_mul_X_pow_eq_monomial,bivariateLaurent_monomial]

end Schinzel.Toric
