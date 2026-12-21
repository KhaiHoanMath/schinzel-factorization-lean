module

public import Schinzel.WeightDeterminant
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-!
# Degree of the branch resultant

Each entry of the Sylvester matrix is zero or a coefficient of F
or its derivative. Differentiation with respect to y does not raise
the degree in x, even in positive characteristic.
-/

namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {F G : Polynomial (K[X])} {L : ℕ}

theorem resultant_degree_bound (m n : ℕ)
    (hF : ∀ i, (F.coeff i).natDegree ≤ L)
    (hG : ∀ i, (G.coeff i).natDegree ≤ L) :
    (F.resultant G m n).natDegree ≤ (m+n)*L := by
  have h (P : K[X]) (hp : P.natDegree ≤ L) : WeightBand 1 0 L P := by
    intro k hk
    simp only [Nat.cast_one, one_mul]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr ((le_natDegree_of_mem_supp k hk).trans hp)⟩
  have hh (i j : Fin (m+n)) : WeightBand 1 ((0:ℤ)+0) ((L:ℤ)+0) (sylvester F G m n i j) := by
    rw [add_zero, add_zero]
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact h _ (hG _)
      · exact WeightBand.zero
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact h _ (hF _)
      · exact WeightBand.zero
  by_cases hr : F.resultant G m n = 0
  · simp [hr]
  have hb := det_weightBand 1 (fun _ => 0) (fun _ => L) (fun _ => 0)
    (sylvester F G m n) hh
  change WeightBand _ _ _ (F.resultant G m n) at hb
  have hdeg := (hb _ (natDegree_mem_support_of_ne_zero hr)).2
  simp only [Nat.cast_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero] at hdeg
  exact_mod_cast hdeg

theorem branch_resultant_degree (hF : ∀ i, (F.coeff i).natDegree ≤ L) :
    (F.resultant F.derivative F.natDegree (F.natDegree - 1)).natDegree ≤
      (2*F.natDegree - 1) * L := by
  rw [show 2*F.natDegree - 1 = F.natDegree + (F.natDegree - 1) by omega]
  refine resultant_degree_bound _ _ hF ?_
  intro i
  rw [coeff_derivative, ← Nat.cast_succ]
  exact natDegree_mul_le.trans (by rw [natDegree_natCast, add_zero]; exact hF _)

end Schinzel
