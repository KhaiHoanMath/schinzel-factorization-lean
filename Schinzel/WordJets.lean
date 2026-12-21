module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Auxiliary polynomials over a finite alphabet

A word of length D in the alphabet 0, …, R − 1 specifies an integral
polynomial. Its jth derivative has at most D terms, and each coefficient
is a digit multiplied by a falling factorial of size at most D^j.
-/

noncomputable section
namespace Schinzel
open Polynomial

variable {D R : ℕ}

/-- The digits are read in increasing order of exponent. -/
def wordPoly (b : Fin D → Fin R) : ℤ[X] :=
  ∑ i : Fin D, C ((b i).val : ℤ) * X ^ (i : ℕ)

theorem wordPoly_coeff (b : Fin D → Fin R) (i : Fin D) :
    (wordPoly b).coeff i = ((b i).val : ℤ) := by
  rw [wordPoly, finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hji
    have hne : (i : ℕ) ≠ j := fun h => hji (Fin.ext h.symm)
    rw [coeff_C_mul_X_pow, ite_eq_right hne]

theorem wordPoly_coeff_zero (b : Fin D → Fin R) {i : ℕ} (hi : D ≤ i) :
    (wordPoly b).coeff i = 0 := by
  rw [wordPoly, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : i ≠ (j : ℕ) := (j.isLt.trans_le hi).ne'
  rw [coeff_C_mul_X_pow, ite_eq_right hne]

theorem wordPoly_injective (D R : ℕ) : Function.Injective (@wordPoly D R) := by
  intro b c he
  funext i
  apply Fin.ext
  exact Int.ofNat_injective ((wordPoly_coeff b i).symm.trans (he.symm ▸ wordPoly_coeff c i))

theorem wordPoly_natDegree_le (b : Fin D → Fin R) : (wordPoly b).natDegree ≤ D :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ h => wordPoly_coeff_zero b h.le

theorem wordPoly_sub_natDegree_le (b c : Fin D → Fin R) :
    (wordPoly b - wordPoly c).natDegree ≤ D :=
  (natDegree_sub_le _ _).trans (max_le (wordPoly_natDegree_le b) (wordPoly_natDegree_le c))

theorem wordPoly_coeff_norm_le (b : Fin D → Fin R) (i : ℕ) :
    ‖algebraMap ℤ ℂ ((wordPoly b).coeff i)‖ ≤ (R : ℝ) := by
  by_cases hi : i < D
  · rw [wordPoly_coeff b ⟨i,hi⟩, map_natCast, Complex.norm_natCast]
    exact Nat.cast_le.mpr (b ⟨i,hi⟩).isLt.le
  · rw [wordPoly_coeff_zero b (le_of_not_gt hi)]
    simp

private theorem word_coeff_sum_bound (f : ℤ[X]) {A : ℝ} (ha : 0 ≤ A)
    (hs : ∀ i, D ≤ i → f.coeff i = 0)
    (hb : ∀ i, ‖algebraMap ℤ ℂ (f.coeff i)‖ ≤ A) :
    (f.map (algebraMap ℤ ℂ)).sum (fun _ x => ‖x‖) ≤ A * (D : ℝ) := by
  have hsub : (f.map (algebraMap ℤ ℂ)).support ⊆ Finset.range D := by
    intro i hi
    apply Finset.mem_range.mpr
    by_contra! he
    apply mem_support_iff.mp hi
    rw [coeff_map, hs _ he, map_zero]
  rw [Polynomial.sum_def]
  refine (Finset.sum_le_card_nsmul _ _ A (fun i _ => ?_)).trans ?_
  · rw [coeff_map]
    exact hb i
  · rw [nsmul_eq_mul, mul_comm A]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card hsub).trans_eq (Finset.card_range _))) ha

theorem wordPoly_sum_le (b : Fin D → Fin R) :
    ((wordPoly b).map (algebraMap ℤ ℂ)).sum (fun _ x => ‖x‖) ≤ (R : ℝ) * (D : ℝ) :=
  word_coeff_sum_bound (wordPoly b) (Nat.cast_nonneg R)
    (fun _ hi => wordPoly_coeff_zero b hi) (wordPoly_coeff_norm_le b)

theorem wordPoly_sub_sum_le (b c : Fin D → Fin R) :
    ((wordPoly b - wordPoly c).map (algebraMap ℤ ℂ)).sum (fun _ x => ‖x‖) ≤
      2 * (R : ℝ) * (D : ℝ) := by
  apply word_coeff_sum_bound _ (mul_nonneg zero_le_two (Nat.cast_nonneg R))
  · intro i hi
    rw [coeff_sub, wordPoly_coeff_zero b hi, wordPoly_coeff_zero c hi, sub_zero]
  · intro i
    rw [coeff_sub, map_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (wordPoly_coeff_norm_le b i)
      (wordPoly_coeff_norm_le c i))

/-- A uniform derivative bound at every complex embedding. -/
theorem wordPoly_jet_le (_hD : 1 ≤ D) (b : Fin D → Fin R) (j : ℕ)
    {E : Type*} [Field E] [CharZero E] (z : E) (φ : E →+* ℂ) :
    ‖φ (aeval z ((derivative^[j]) (wordPoly b)))‖ ≤
      (R : ℝ) * (D : ℝ) ^ (j + 1) * max 1 ‖φ z‖ ^ D := by
  rw [wordPoly, iterate_derivative_sum, map_sum, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin D, (R : ℝ) * ((D : ℝ) ^ j * max 1 ‖φ z‖ ^ D) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, C_eq_natCast]
      simp only [map_mul, map_natCast, map_pow, aeval_X, norm_mul, Complex.norm_natCast, norm_pow]
      have hfac : ((i : ℕ).descFactorial j : ℝ) ≤ (D : ℝ) ^ j := by
        exact_mod_cast (Nat.descFactorial_le_pow i.val j).trans (Nat.pow_le_pow_left i.isLt.le _)
      apply mul_le_mul (Nat.cast_le.mpr (b i).isLt.le) _ (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _)
      apply mul_le_mul hfac _ (pow_nonneg (norm_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) ((Nat.sub_le _ _).trans i.isLt.le))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ']
      simp only [mul_assoc]
      exact mul_left_comm ..

end Schinzel
