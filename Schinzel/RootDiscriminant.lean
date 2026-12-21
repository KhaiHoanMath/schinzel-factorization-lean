module

public import Schinzel.ChordalRatio
public import Schinzel.RootGauss
public import Schinzel.DiscriminantScale
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

/-!
# The discriminant in root coordinates

Use the resultant of the polynomial and its derivative. At a root the
derivative equals the product of differences from the remaining roots.
This identity does not require the roots to be distinct.
-/

namespace Schinzel
open Polynomial Finset

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem root_product_degree (z : ι → K) :
    (∏ i, (X - C (z i))).natDegree = Fintype.card ι := by
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

private theorem derivative_at_node (z : ι → K) (i : ι) :
    eval (z i) (derivative (∏ j, (X - C (z j)))) =
      ∏ j, if i = j then (1 : K) else z i - z j := by
  rw [← mul_prod_erase univ (fun j => X - C (z j)) (mem_univ i),
    derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X,
    eval_C, sub_self, zero_mul, add_zero, eval_prod]
  rw [← prod_erase univ (f := fun j => if i = j then (1 : K) else z i - z j) (a := i)
    (by simp)]
  refine prod_congr rfl fun j hj => ?_
  rw [ite_eq_right (mem_erase.mp hj).1.symm, eval_sub, eval_X, eval_C]

theorem root_discr_abs [Nonempty ι] (v : AbsoluteValue K ℝ) (z : ι → K) :
    v (∏ i, (X - C (z i))).discr = v (∏ i, ∏ j, if i = j then 1 else z j - z i) := by
  let f := ∏ i, (X - C (z i))
  have hm : f.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hdeg : 0 < f.natDegree := (root_product_degree z).symm ▸ Fintype.card_pos
  have hres := resultant_deriv (natDegree_pos_iff_degree_pos.mp hdeg)
  rw [hm.leadingCoeff, mul_one] at hres
  have hr := resultant_prod_left univ (fun i => X - C (z i)) f.derivative
    (f.natDegree - 1) (by simp) (natDegree_derivative_le _)
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ (natDegree_derivative_le f)] at hr
  have h := congrArg v (hres.symm.trans hr)
  rw [map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul] at h
  refine h.trans ?_
  rw [map_prod v, map_prod v]
  apply prod_congr rfl
  intro i _
  unfold f
  rw [derivative_at_node, map_prod v, map_prod v]
  apply prod_congr rfl
  intro j _
  split
  · rfl
  · exact v.map_sub _ _

/-- The normalized discriminant is the product over ordered pairs.
The leading coefficient cancels, also when it is not a local unit. -/
theorem chordalProduct_discr [Nonempty ι] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (z : ι → K) (H : K[X]) (c : K) (hc : c ≠ 0)
    (he : H = C c * ∏ i, (X - C (z i))) :
    chordalProduct v z = v H.discr / H.gaussNorm v 1 ^ (2 * (H.natDegree - 1)) := by
  have hd : 0 < (∏ i, (X - C (z i))).natDegree := by
    rw [root_product_degree]
    exact Fintype.card_pos
  rw [he, discr_C_mul _ hd c hc, map_mul, map_pow, gaussNorm_mul hv zero_lt_one,
    gaussNorm_C, mul_pow, natDegree_C_mul hc, root_product_degree, mul_div_mul_left _
      _ (pow_ne_zero _ (v.pos hc).ne'), root_discr_abs, root_gauss_norm v hv, chordalProduct_ratio]

end Schinzel
