module

public import Schinzel.CoverHeight
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

/-!
# Height on a power line

At an infinite place the sum norm controls the leading term at a root:
if the root is outside the unit disc, the remaining terms have degree
at least one less. At a finite place the corresponding estimate follows
from multiplicativity of the Gauss norm. Thus the coefficient height with
the sum norm at infinity gives the root bound without an additive error.
-/

noncomputable section
namespace Schinzel
open Polynomial NumberField Real
variable {K : Type*} [Field K] [NumberField K] {p : K[X]} {x : K}
  {G : Polynomial (K[X])} {L B : ℕ}

/-- Absolute logarithmic height of a single element. -/
def pointHeight (x : K) : ℝ :=
  Height.logHeight₁ x / Module.finrank ℚ K

theorem pointHeight_pow (x : K) (n : ℕ) : pointHeight (x ^ n) = n * pointHeight x := by
  rw [pointHeight, Height.logHeight₁_pow, mul_div_assoc, pointHeight]

theorem pointHeight_nonneg (x : K) : 0 ≤ pointHeight x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem finitePlace_root_bound (v : FinitePlace K) (hx : p.eval x = 0) :
    v p.leadingCoeff * max 1 (v x) ≤ gauss v p := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from hx)
  rw [leadingCoeff_mul, (monic_X_sub_C x).leadingCoeff, one_mul, gauss_mul,
    gauss, gaussNorm_X_sub_C, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_gauss_leadingCoeff v q) (le_max_of_le_left zero_le_one)

omit [NumberField K] in
theorem infinitePlace_root_bound (w : InfinitePlace K) (hp : p ≠ 0) (hx : p.eval x = 0) :
    w p.leadingCoeff * max 1 (w x) ≤ ∑ i ∈ p.support, w (p.coeff i) := by
  have hd := natDegree_mem_support_of_ne_zero hp
  rcases le_total (w x) 1 with h|h
  · rw [max_eq_left h, mul_one]
    exact Finset.single_le_sum (f := fun i => w (p.coeff i)) (fun _ _ => w.val.nonneg _) hd
  rw [max_eq_right h]
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le h) p.natDegree)
  rw [eval_eq_sum, Polynomial.sum, ← Finset.add_sum_erase _ _ hd] at hx
  have he : p.leadingCoeff * x ^ p.natDegree =
      -(∑ i ∈ p.support.erase p.natDegree, p.coeff i * x ^ i) :=
    eq_neg_of_add_eq_zero_left hx
  rw [mul_right_comm]
  nth_rw 1 [← map_pow]
  rw [← map_mul, he, InfinitePlace.coe_apply, w.val.map_neg,
    Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (w.val.sum_le _ _) (w.val.nonneg x)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset _ _) (fun _ _ _ => mul_nonneg (w.val.nonneg _) (pow_nonneg
      (w.val.nonneg x) _)))
  intro i hi
  obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
  rw [map_mul, map_pow, mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h
    (Nat.succ_le_of_lt (lt_of_le_of_ne (le_natDegree_of_mem_supp _ hi) hne))) (w.val.nonneg _)

private theorem posLog_finite_support (x : K) :
    Function.HasFiniteSupport (fun v : FinitePlace K => posLog (v x)) := by
  by_cases hx : x = 0
  · simp [hx, Function.HasFiniteSupport, Function.support]
  exact (FinitePlace.hasFiniteMulSupport hx).subset fun v hv h =>
    hv (by simp [show v x = 1 from h])

/-- The leading coefficient cancels globally by the product formula. -/
theorem pointHeight_le_coefficientHeight (hp : p ≠ 0) (hx : p.eval x = 0) :
    pointHeight x ≤ coefficientHeight p := by
  classical
  have hl := leadingCoeff_ne_zero.mpr hp
  have h₁ := gauss_log_support hp
  have h₂ := posLog_finite_support x
  have h₃ := FinitePlace.hasFiniteMulSupport hl
  let S := h₁.toFinset ∪ h₂.toFinset ∪ h₃.toFinset
  have hS₁ : h₁.toFinset ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hS₂ : h₂.toFinset ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hS₃ : h₃.toFinset ⊆ S := Finset.subset_union_right
  have hfin (v : FinitePlace K) (_ : v ∈ S) :
      log (v p.leadingCoeff) + posLog (v x) ≤ log (gauss v p) := by
    have hm : 0 < max 1 (v x) := zero_lt_one.trans_le (le_max_left ..)
    rw [posLog_eq_log_max_one (show 0 ≤ v x from v.val.nonneg _), ← log_mul (show v p.leadingCoeff ≠ 0 from (v.val.pos hl).ne') hm.ne']
    exact log_le_log (mul_pos (v.val.pos hl) hm) (finitePlace_root_bound v hx)
  have hinf (w : InfinitePlace K) (_ : w ∈ Finset.univ) :
      w.mult * log (w p.leadingCoeff) + w.mult * posLog (w x) ≤
        w.mult * log (∑ i ∈ p.support, w (p.coeff i)) := by
    have hm : 0 < max 1 (w x) := zero_lt_one.trans_le (le_max_left ..)
    rw [← mul_add, posLog_eq_log_max_one (show 0 ≤ w x from w.val.nonneg _), ← log_mul (show w p.leadingCoeff ≠ 0 from (w.val.pos hl).ne') hm.ne']
    exact mul_le_mul_of_nonneg_left (log_le_log (mul_pos (w.val.pos hl) hm)
      (infinitePlace_root_bound w hp hx)) (Nat.cast_nonneg _)
  have hf := Finset.sum_le_sum hfin
  have ha := Finset.sum_le_sum hinf
  rw [Finset.sum_add_distrib] at hf ha
  rw [pointHeight, coefficientHeight, NumberField.logHeight₁_eq,
    finsum_eq_sum_of_support_toFinset_subset _ h₁ hS₁,
    finsum_eq_sum_of_support_toFinset_subset _ h₂ hS₂]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [hf, ha, determinant_product_formula hl S hS₃]

theorem finitePlace_eval_bound (v : FinitePlace K) (x : K) (hp : p.natDegree ≤ L) :
    v (p.eval x) ≤ gauss v p * max 1 (v x) ^ L := by
  by_cases h : p = 0
  · simp [h]
  rw [eval_eq_sum, Polynomial.sum]
  refine (IsNonarchimedean.apply_sum_le_sup v.add_le
    (support_nonempty.mpr h)).trans (Finset.sup'_le _ _ ?_)
  intro i hi
  rw [map_mul, map_pow]
  exact mul_le_mul (le_gauss v p i) ((pow_le_pow_left₀ (v.val.nonneg x)
    (le_max_right 1 _) _).trans (pow_le_pow_right₀ (le_max_left ..)
      ((le_natDegree_of_mem_supp _ hi).trans hp))) (pow_nonneg (v.val.nonneg _) _)
        (gauss_nonneg v p)

omit [NumberField K] in
theorem infinitePlace_eval_bound (w : InfinitePlace K) (x : K) (hp : p.natDegree ≤ L) :
    w (p.eval x) ≤ (∑ i ∈ p.support, w (p.coeff i)) * max 1 (w x) ^ L := by
  rw [eval_eq_sum, Polynomial.sum, Finset.sum_mul]
  refine (w.val.sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [map_mul, map_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (w.val.nonneg x)
    (le_max_right 1 _) _).trans (pow_le_pow_right₀ (le_max_left ..)
      ((le_natDegree_of_mem_supp _ hi).trans hp))) (w.val.nonneg _)

theorem gauss_eval_fibre_le (v : FinitePlace K) (x : K)
    (hG : ∀ i, (G.coeff i).natDegree ≤ L) :
    gauss v (G.map (evalRingHom x)) ≤ planeGauss v G * max 1 (v x) ^ L := by
  by_cases hg : G = 0
  · simp [hg, planeGauss]
  rw [planeGauss, dite_eq_left (support_nonempty.mpr hg)]
  apply gauss_le_of_forall
  intro i
  rw [coeff_map, coe_evalRingHom]
  refine (finitePlace_eval_bound v x (hG i)).trans (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg (le_max_of_le_left zero_le_one) _))
  by_cases hi : i ∈ G.support
  · exact Finset.le_sup' (fun j => gauss v (G.coeff j)) hi
  · rw [notMem_support_iff.mp hi, gauss_zero]
    obtain ⟨j,hj⟩ := support_nonempty.mpr hg
    exact Finset.le_sup'_of_le (f := fun r => gauss v (G.coeff r)) hj (gauss_nonneg v _)

omit [NumberField K] in
theorem sum_eval_fibre_le (w : InfinitePlace K) (x : K)
    (hG : ∀ i, (G.coeff i).natDegree ≤ L) :
    (∑ i ∈ (G.map (evalRingHom x)).support, w ((G.map (evalRingHom x)).coeff i)) ≤
      (∑ j ∈ G.support, ∑ i ∈ (G.coeff j).support, w ((G.coeff j).coeff i)) *
        max 1 (w x) ^ L := by
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _)
    (fun _ _ _ => w.val.nonneg _)).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [coeff_map, coe_evalRingHom]
  exact infinitePlace_eval_bound w x (hG i)

omit [NumberField K] in
private theorem sum_coeff_pos (w : InfinitePlace K) (hp : p ≠ 0) :
    0 < ∑ i ∈ p.support, w (p.coeff i) :=
  (w.val.pos (leadingCoeff_ne_zero.mpr hp)).trans_le (Finset.single_le_sum
    (f := fun i => w (p.coeff i)) (fun _ _ => w.val.nonneg _)
      (natDegree_mem_support_of_ne_zero hp))

/-- Specialize in the first variable. The number of rows does not enter
the error term, even when the degree in the second variable drops. -/
theorem coefficientHeight_eval_fibre_le (hG : ∀ i, (G.coeff i).natDegree ≤ L)
    (hn : G.map (evalRingHom x) ≠ 0) :
    coefficientHeight (G.map (evalRingHom x)) ≤ planeCoefficientHeight G + L * pointHeight x := by
  classical
  let p := G.map (evalRingHom x)
  let P := planeSpecialize (L+1) G
  have hP : P ≠ 0 := planeSpecialize_ne_zero (Nat.lt_succ_self L) hG
    (by intro h; exact hn (by simp [h]))
  have h₁ := gauss_log_support hn
  have h₂ := gauss_log_support hP
  have h₃ := posLog_finite_support x
  let S := h₁.toFinset ∪ h₂.toFinset ∪ h₃.toFinset
  have hS₁ : h₁.toFinset ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hS₂ : h₂.toFinset ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hS₃ : h₃.toFinset ⊆ S := Finset.subset_union_right
  have hfin (v : FinitePlace K) (_ : v ∈ S) :
      log (gauss v p) ≤ log (gauss v P) + L * posLog (v x) := by
    have hm : 0 < max 1 (v x) := zero_lt_one.trans_le (le_max_left ..)
    rw [posLog_eq_log_max_one (show 0 ≤ v x from v.val.nonneg _), ← log_pow _ L,
      ← log_mul (gauss_pos v hP).ne' (pow_pos hm L).ne', show gauss v P = _ from
        gauss_planeSpecialize v (Nat.lt_succ_self L) hG]
    exact log_le_log (gauss_pos v hn) (gauss_eval_fibre_le v x hG)
  have hinf (w : InfinitePlace K) (_ : w ∈ Finset.univ) :
      w.mult * log (∑ i ∈ p.support, w (p.coeff i)) ≤
        w.mult * log (∑ i ∈ P.support, w (P.coeff i)) + L * (w.mult * posLog (w x)) := by
    have hm : 0 < max 1 (w x) := zero_lt_one.trans_le (le_max_left ..)
    rw [mul_left_comm (L : ℝ), ← mul_add, posLog_eq_log_max_one (show 0 ≤ w x from w.val.nonneg _), ← log_pow _ L,
      ← log_mul (sum_coeff_pos w hP).ne' (pow_pos hm L).ne']
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply log_le_log (sum_coeff_pos w hn)
    rw [show (∑ i ∈ P.support, w (P.coeff i)) = _ from
      planeSpecialize_coeff_sum (Nat.lt_succ_self L) hG w]
    exact sum_eval_fibre_le w x hG
  have hf := Finset.sum_le_sum hfin
  have ha := Finset.sum_le_sum hinf
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hf ha
  rw [← coefficientHeight_planeSpecialize (Nat.lt_succ_self L) hG,
    coefficientHeight, coefficientHeight, pointHeight, NumberField.logHeight₁_eq,
    finsum_eq_sum_of_support_toFinset_subset _ h₁ hS₁,
    finsum_eq_sum_of_support_toFinset_subset _ h₂ hS₂,
    finsum_eq_sum_of_support_toFinset_subset _ h₃ hS₃, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change (∑ v ∈ S, log (gauss v p)) +
      (∑ w : InfinitePlace K, w.mult * log (∑ i ∈ p.support, w (p.coeff i))) ≤
    ((∑ v ∈ S, log (gauss v P)) +
      (∑ w : InfinitePlace K, w.mult * log (∑ i ∈ P.support, w (P.coeff i)))) + _
  linarith only [hf, ha]

theorem powerLine_height_le (hG : ∀ i, (G.coeff i).natDegree ≤ L)
    (hn : G.map (evalRingHom x) ≠ 0) (hx : (planeSpecialize B G).eval x = 0) :
    B * pointHeight x ≤ planeCoefficientHeight G + L * pointHeight x := by
  have hr : (G.map (evalRingHom x)).eval (x ^ B) = 0 := by
    have h := eval₂_at_apply (p := G) (evalRingHom x) (X ^ B)
    rw [map_pow, coe_evalRingHom, eval_X] at h
    rw [eval_map, h]
    exact hx
  rw [← pointHeight_pow]
  exact (pointHeight_le_coefficientHeight hn hr).trans (coefficientHeight_eval_fibre_le hG hn)

end Schinzel
