module

public import Schinzel.ToricLocalInputs

@[expose] public section

/-!
# Normal crossings are preserved by clearing denominators

Scaling the roots by a Laurent unit multiplies the discriminant by
another Laurent unit. Thus clearing the denominators simply translates
the support, so the ordinary model retains the ordering of the branch
divisor.
-/

namespace Schinzel.Toric
open Polynomial AddMonoidAlgebra

variable {K : Type*} [Field K] {s : ℕ} {q : Polynomial (Laurent K s)}
    {U Δ : Laurent K s}

lemma Ordered.unit_mul (h : Ordered Δ) (hu : IsUnit U) : Ordered (U*Δ) := by
  obtain ⟨v,c,_,rfl⟩ := unit_single hu
  intro x hx y hy
  rw [Finsupp.mem_support_iff,coeff_single_mul_apply] at hx hy
  have hx' := Finsupp.mem_support_iff.mpr (mul_ne_zero_iff.mp hx).2
  have hy' := Finsupp.mem_support_iff.mpr (mul_ne_zero_iff.mp hy).2
  exact (h _ hx' _ hy').imp le_of_add_le_add_left le_of_add_le_add_left

lemma derivative_scale [CharZero K] (m : Laurent K s) :
    (q.scaleRoots m).derivative = q.derivative.scaleRoots m := by
  let _ := charZero_of_injective_algebraMap (algebraMap K (Laurent K s)).injective
  ext i
  rw [coeff_derivative,coeff_scaleRoots,coeff_scaleRoots,coeff_derivative,natDegree_derivative]
  rw [show q.natDegree - (i+1) = q.natDegree - 1 - i by omega]
  rw [mul_right_comm]

lemma branch_scale [CharZero K] (q : Polynomial (Laurent K s)) (m : Laurent K s) :
    branch (q.scaleRoots m) = m^(q.natDegree * q.derivative.natDegree) * branch q := by
  unfold branch
  rw [derivative_scale,resultant_scaleRoots]

variable {p : Polynomial (Laurent K 2)} {P : Polynomial (Polynomial (K[X]))}

theorem OrdinaryModel.ordered [CharZero K] (h : OrdinaryModel p P)
    (ho : Ordered (branch p)) (hn : branch p ≠ 0) :
    Ordered (branch (P.map cornerBase)) ∧ branch (P.map cornerBase) ≠ 0 := by
  obtain ⟨_,m,hm,he⟩ := h
  rw [he,branch_scale]
  exact ⟨ho.unit_mul (hm.pow _),mul_ne_zero (pow_ne_zero _ hm.ne_zero) hn⟩

end Schinzel.Toric
