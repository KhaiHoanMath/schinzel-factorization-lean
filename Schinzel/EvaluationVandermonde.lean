module

public import Schinzel.RootDiscriminant
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# The square of the Vandermonde determinant

The two signs in the discriminant formula cancel. We keep the signs
until the last step so that the result is an identity in the field,
valid at all of its places simultaneously.
-/

namespace Schinzel
open Polynomial Matrix Finset

variable {L : Type*} [Field L] {d : ℕ}

private theorem vandermonde_sign (d : ℕ) :
    (∏ i : Fin d, ∏ _j ∈ Ioi i, (-1 : L)) = (-1 : L) ^ (d * (d - 1) / 2) := by
  simp only [prod_const, Fin.card_Ioi, prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => d - 1 - i), sum_range_reflect (fun i => i), sum_range_id]

private theorem derivative_off_diagonal (z : Fin d → L) (i : Fin d) :
    eval (z i) (derivative (∏ j, (X - C (z j)))) =
      ∏ j ∈ ({i} : Finset (Fin d))ᶜ, (z i - z j) := by
  rw [← mul_prod_erase univ (fun j => X - C (z j)) (mem_univ i),
    derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X,
    eval_C, sub_self, zero_mul, add_zero, eval_prod]
  refine prod_congr (by ext j; simp) ?_
  intro j _
  rw [eval_sub, eval_X, eval_C]

/-- The field identity, including repeated roots and inseparable polynomials. -/
theorem discr_monic_vandermonde [NeZero d] (z : Fin d → L) :
    (∏ i, (X - C (z i))).discr = (vandermonde z).det ^ 2 := by
  let f := ∏ i, (X - C (z i))
  have hm : f.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hdeg : f.natDegree = d := (root_product_degree z).trans (Fintype.card_fin d)
  have hd : 0 < f.natDegree := hdeg.symm ▸ NeZero.pos d
  have hres := resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)
  rw [hm.leadingCoeff, mul_one] at hres
  have hr := resultant_prod_left univ (fun i => X - C (z i)) f.derivative
    (f.natDegree - 1) (by simp) (natDegree_derivative_le _)
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ (natDegree_derivative_le f)] at hr
  have he := hres.symm.trans hr
  rw [hdeg] at he
  apply mul_left_cancel₀ (pow_ne_zero (d * (d - 1) / 2) (neg_ne_zero.mpr (one_ne_zero : (1 : L) ≠ 0)))
  refine he.trans ?_
  unfold f
  simp_rw [derivative_off_diagonal]
  rw [← prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun j i => z i - z j),
    ← vandermonde_sign, det_vandermonde]
  simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [← neg_sub (z j) (z i), neg_mul, neg_one_mul, sq]

end Schinzel
