module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable

@[expose] public section

/-!
# Fibres away from the derivative resultant

Away from its zeros the degree stays constant and the specialised
equation is separable. Avoiding the zeros of the constant term as
well gives exactly n distinct nonzero roots in an algebraically closed field.
-/

noncomputable section
namespace Schinzel
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] {F : Polynomial (K[X])} {x y : K}

/-- The polynomial cutting out the exceptional fibres of a plane
model. The constant coefficient in y accounts for branches at zero. -/
def fibreExceptional (F : Polynomial (K[X])) : K[X] :=
  F.resultant F.derivative F.natDegree (F.natDegree - 1) * F.coeff 0

theorem fibre_regular_degree (hd : 0 < F.natDegree)
    (hx : (fibreExceptional F).eval x ≠ 0) :
    (F.map (evalRingHom x)).natDegree = F.natDegree := by
  rw [fibreExceptional, resultant_deriv (natDegree_pos_iff_degree_pos.mp hd),
    eval_mul, eval_mul, eval_mul] at hx
  exact natDegree_map_of_leadingCoeff_ne_zero _ (right_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul hx)))

theorem fibre_regular_separable [CharZero K] (hd : 0 < F.natDegree)
    (hx : (fibreExceptional F).eval x ≠ 0) :
    (F.map (evalRingHom x)).Separable := by
  have he := fibre_regular_degree hd hx
  rw [fibreExceptional, eval_mul] at hx
  by_contra hs
  have hn : F.map (evalRingHom x) ≠ 0 := ne_zero_of_natDegree_gt (hd.trans_eq he.symm)
  have h := resultant_eq_zero_iff.mpr ⟨Or.inl hn, (separable_def _).not.mp hs⟩
  rw [natDegree_derivative, he, derivative_map, resultant_map_map] at h
  exact left_ne_zero_of_mul hx h

theorem fibre_regular_root [CharZero K] (hd : 0 < F.natDegree)
    (hx : (fibreExceptional F).eval x ≠ 0) (hy : (F.map (evalRingHom x)).eval y = 0) :
    y ≠ 0 ∧ (F.map (evalRingHom x)).derivative.eval y ≠ 0 := by
  constructor
  · rintro rfl
    rw [fibreExceptional, eval_mul] at hx
    rw [← coeff_zero_eq_eval_zero, coeff_map] at hy
    exact right_ne_zero_of_mul hx hy
  · intro hz
    obtain ⟨a, b, he⟩ := (separable_def' _).mp (fibre_regular_separable hd hx)
    have h := congrArg (eval y) he
    rw [eval_add, eval_mul, eval_mul, hy, hz, mul_zero, mul_zero, add_zero, eval_one] at h
    exact zero_ne_one h

theorem fibre_regular_card [CharZero K] [IsAlgClosed K] (hd : 0 < F.natDegree)
    (hx : (fibreExceptional F).eval x ≠ 0) :
    (F.map (evalRingHom x)).roots.toFinset.card = F.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots (fibre_regular_separable hd hx)),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, fibre_regular_degree hd hx]

end Schinzel
