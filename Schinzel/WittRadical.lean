module
public import Schinzel.WittAtlas

/-! # The asymmetric estimate in terms of the finite primes -/

@[expose] public section
namespace Schinzel.Witt.ArithmeticPlaces
noncomputable section

open NumberField Real

variable {K : Type*} [Field K] [NumberField K]

/-- The logarithmic radical of the divisor of x, normalized by the degree. -/
def divisorRadical (x : K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if primeOrder v x = 0 then 0 else primeStep v) / degree K

/-- Each positive order contributes just once. -/
def numeratorRadical (y : K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if 0 < primeOrder v y then primeStep v else 0) / degree K

private theorem zero_order {x : K} (hx : x ≠ 0) {v : FinitePlace K} (h : v x = 1) :
    primeOrder v x = 0 := by
  have h' := primeOrder_log v hx
  rw [h, log_one, neg_zero] at h'
  exact_mod_cast (mul_eq_zero.mp h'.symm).resolve_right (primeStep_pos v).ne'

theorem rho_eq_divisorRadical {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) :
    (canonical hx hy).ρ = divisorRadical x := by
  have hs : Function.support (fun v : FinitePlace K ↦
      if primeOrder v x = 0 then (0 : ℝ) else primeStep v) ⊆ (support hx hy : Set _) := by
    intro v hv
    apply (Set.Finite.mem_toFinset _).mpr
    exact Or.inl fun h ↦ hv (by simp [zero_order hx h])
  have hi (v : InfinitePlace K) : (infinite v hx hy).rad = 0 := by
    unfold Place.rad
    split <;> rfl
  rw [divisorRadical, finsum_eq_sum_of_support_subset _ hs]
  simp only [Places.ρ, canonical, places, mean_eq, row, hi, mul_zero, Finset.sum_const_zero, zero_add]
  simp only [finite,
    Place.rad, Place.step, Place.L,
    mul_eq_zero, (primeStep_pos _).ne', or_false, Int.cast_eq_zero,
    Finset.sum_coe_sort (support hx hy) (fun v ↦
      if primeOrder v x = 0 then (0 : ℝ) else primeStep v)]

private theorem mean_pos_order {y : K} (hy : y ≠ 0) {S : Finset (FinitePlace K)}
    (hs : Supports S y) :
    mean (weight S) (fun i ↦ max (localLog S y i) 0) = height y := by
  have ht : Function.support (fun v : FinitePlace K ↦ Real.posLog (v y)) ⊆ (S : Set _) := by
    intro v hv
    apply hs
    rw [Function.mem_support] at hv
    exact fun he ↦ hv (by simp [show v y = 1 from he])
  have hlog (t : ℝ) : Real.posLog t = max (Real.log t) 0 := by
    rw [Real.posLog_def, Pi.sup_apply, Pi.zero_apply, max_comm]
  have he : mean (weight S) (fun i ↦ max (localLog S y i) 0) =
      mean (weight S) (localLog S y) +
        mean (weight S) (fun i ↦ max (-(localLog S y i)) 0) := by
    simp only [mean, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total (localLog S y i) 0 with h|h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  rw [he, logarithmic_product_formula hy hs, zero_add, height, NumberField.logHeight₁_eq,
    finsum_eq_sum_of_support_subset _ ht]
  simp only [mean_eq, localLog, neg_neg, hlog, Finset.sum_coe_sort S
    (fun v ↦ max (Real.log (v y)) 0)]

private theorem finite_excess (v : FinitePlace K) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) :
    (finite v hx hy).excess = (finite v hx hy).J -
      if 0 < primeOrder v (x-1) then primeStep v else 0 := by
  let m := primeOrder v (x-1)
  change max (max ((m:ℝ) * primeStep v) 0 - primeStep v) 0 =
    max ((m:ℝ) * primeStep v) 0 - if 0 < m then primeStep v else 0
  have hσ := primeStep_pos v
  split
  · rename_i hm
    have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h' := mul_le_mul_of_nonneg_right h hσ.le
    rw [max_eq_left (by linarith : 0 ≤ (m:ℝ)*primeStep v), max_eq_left (by linarith)]
  · rename_i hm
    have h : (m : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hm
    rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg h hσ.le),
      max_eq_right (by linarith), sub_zero]

theorem excess_eq_height_sub {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) :
    (canonical hx hy).E = height (x-1) - numeratorRadical (x-1) := by
  let S := support hx hy
  have hs : Supports S (x-1) := fun _ hv ↦ (Set.Finite.mem_toFinset _).mpr (.inr hv)
  let rad (v : FinitePlace K) := if 0 < primeOrder v (x-1) then primeStep v else 0
  have hr : Function.support rad ⊆ (S : Set _) := by
    intro v hv
    exact hs fun h ↦ hv (by simp [rad, zero_order hy h])
  have hrad : numeratorRadical (x-1) = (∑ v : ↥S, rad v.val) / degree K := by
    rw [numeratorRadical, finsum_eq_sum_of_support_subset _ hr, Finset.sum_coe_sort S rad]
  have hi (v : InfinitePlace K) : (infinite v hx hy).excess = (infinite v hx hy).J := by
    simp only [Place.excess, Place.J, infinite, Place.step, sub_zero, max_assoc, max_self]
  have hJ : height (x-1) = mean (weight S) (fun i ↦ (row S hx hy i).J) := by
    simp only [Place.J, row_M, mean_pos_order hy hs]
  rw [hJ, hrad]
  change mean (weight S) (fun i ↦ (row S hx hy i).excess) = _
  simp only [mean_eq, row, hi, finite_excess, Finset.sum_sub_distrib, rad,
    ← sub_div, ← add_sub_assoc]

/-! ## Control of the radical under monomial maps -/

private theorem rad_le_abs (v : Place) : v.rad ≤ |v.L| := by
  unfold Place.rad
  split
  · exact abs_nonneg _
  · rename_i hv
    cases v with
    | infinite => exact abs_nonneg _
    | finite σ m n hσ _ _ =>
      have hm : m ≠ 0 := fun h ↦ hv (by simp [Place.L, h])
      have h : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      simp only [Place.step, Place.L, abs_mul, abs_of_pos hσ]
      exact le_mul_of_one_le_left hσ.le h

theorem divisorRadical_le_height {x : K} (hx : x ≠ 0) : divisorRadical x ≤ 2*height x := by
  by_cases hy : x-1 = 0
  · have h₁ (v : FinitePlace K) : primeOrder v (1 : K) = 0 := zero_order one_ne_zero (map_one v)
    simp [sub_eq_zero.mp hy, divisorRadical, h₁, height]
  let P := canonical hx hy
  have he : P.h = height x := by unfold P canonical; apply places_h
  rw [← rho_eq_divisorRadical hx hy, ← he, ← P.abs_mean]
  exact P.mono (fun i ↦ rad_le_abs (P.v i))

private def term (x : K) (v : FinitePlace K) := if primeOrder v x = 0 then 0 else primeStep v

private theorem term_nonneg (x : K) (v : FinitePlace K) : 0 ≤ term x v := by
  unfold term
  split
  · exact le_rfl
  · exact (primeStep_pos v).le

private theorem term_finite {x : K} (hx : x ≠ 0) : (term x).HasFiniteSupport := by
  apply (FinitePlace.hasFiniteMulSupport hx).subset
  intro v hv h
  exact hv (by simp [term, zero_order hx h])

private theorem term_prod_zpow {ι : Type*} (s : Finset ι) {x : ι → K}
    (hx : ∀ i ∈ s, x i ≠ 0) (a : ι → ℤ) (v : FinitePlace K) :
    term (∏ i ∈ s, x i ^ a i) v ≤ ∑ i ∈ s, term (x i) v := by
  by_cases h : ∃ i ∈ s, primeOrder v (x i) ≠ 0
  · obtain ⟨i, hi, ho⟩ := h
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ term (x i) v)
      (fun j _ ↦ term_nonneg (x j) v) hi)
    simp only [term, ite_eq_right ho]
    split
    · exact (primeStep_pos v).le
    · exact le_rfl
  push Not at h
  have hv : v (∏ i ∈ s, x i ^ a i) = 1 := by
    rw [map_prod]
    apply Finset.prod_eq_one
    intro i hi
    have hv₀ := primeOrder_log v (hx i hi)
    rw [h i hi, Int.cast_zero, zero_mul, neg_eq_zero] at hv₀
    have hv₁ : v (x i) = 1 := by rw [← exp_log (v.pos_iff.mpr (hx i hi)), hv₀, exp_zero]
    rw [map_zpow₀, hv₁, one_zpow]
  have hn := Finset.prod_ne_zero_iff.mpr fun i hi ↦ zpow_ne_zero (a i) (hx i hi)
  rw [term, ite_eq_left (zero_order hn hv)]
  exact Finset.sum_nonneg fun _ _ ↦ term_nonneg _ _

/-- The radical bound is independent of the exponents, which can have
either sign. A nonunit in the product requires a nonunit in some factor. -/
theorem divisorRadical_prod_zpow {ι : Type*} (s : Finset ι) {x : ι → K}
    (hx : ∀ i ∈ s, x i ≠ 0) (a : ι → ℤ) :
    divisorRadical (∏ i ∈ s, x i ^ a i) ≤ ∑ i ∈ s, divisorRadical (x i) := by
  have hn := Finset.prod_ne_zero_iff.mpr fun i hi ↦ zpow_ne_zero (a i) (hx i hi)
  change (∑ᶠ v, term (∏ i ∈ s, x i ^ a i) v) / degree K ≤
    ∑ i ∈ s, (∑ᶠ v, term (x i) v) / degree K
  rw [← Finset.sum_div, sum_finsum_comm s (fun i ↦ term (x i)) (fun i hi ↦ term_finite (hx i hi))]
  apply div_le_div_of_nonneg_right _ degree_pos.le
  apply finsum_le_finsum (term_finite hn) _ (term_prod_zpow s hx a)
  apply (s.finite_toSet.biUnion (fun i hi ↦ term_finite (hx i hi))).subset
  intro v hv
  by_contra h
  exact hv (Finset.sum_eq_zero fun i hi ↦ by
    by_contra hn'
    exact h (Set.mem_iUnion₂.mpr ⟨i, hi, hn'⟩))

/-- This is the prime contribution used for a critical value. -/
theorem divisorRadical_prod_zpow_le_height {ι : Type*} (s : Finset ι) {x : ι → K}
    (hx : ∀ i ∈ s, x i ≠ 0) (a : ι → ℤ) :
    divisorRadical (∏ i ∈ s, x i ^ a i) ≤ 2 * ∑ i ∈ s, height (x i) := by
  rw [Finset.mul_sum]
  exact (divisorRadical_prod_zpow s hx a).trans
    (Finset.sum_le_sum (fun i hi ↦ divisorRadical_le_height (hx i hi)))

end
end Schinzel.Witt.ArithmeticPlaces

namespace Schinzel.Witt.LineAtlas

open ArithmeticPlaces Real

/-- The asymmetric estimate in the normalization of the manuscript,
written directly in terms of the two sums over distinct finite primes. -/
theorem asymmetric_height_prime_sums {K : Type} [Field K] [NumberField K]
    (h : AffineVanishing K) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) {R : ℕ} (hr : 4 ≤ R) :
    height (x-1) - numeratorRadical (x-1) ≤ (40+18*(6*(16+denominatorConstant))) *
      (height x/R + (R : ℝ)^3*divisorRadical x +
        (R : ℝ)^(32^18 : ℕ)*((1+log (degree K))^(32^18 : ℕ)+logRootDiscr K)) := by
  rw [← excess_eq_height_sub hx hy, ← rho_eq_divisorRadical hx hy]
  exact asymmetric_of_affine h hx hy hr

end Schinzel.Witt.LineAtlas
