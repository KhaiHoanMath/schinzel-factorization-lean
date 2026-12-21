module

public import Schinzel.CoverHeight
public import Schinzel.OnePlace

@[expose] public section

/-!
# A lower bound for normalized coefficients

The finite places contribute nonnegative terms to the sum of local
deficits. At a chosen infinite place the logarithm of the normalized
coefficient is therefore bounded below by minus the unnormalized height.
-/

namespace Schinzel
open Polynomial NumberField Real
variable {K : Type*} [Field K] [NumberField K]

theorem coefficient_ratio_lower {P : K[X]} {i : ℕ} (hi : P.coeff i ≠ 0)
    (w : InfinitePlace K) :
    exp (-((Module.finrank ℚ K : ℝ) * coefficientHeight P)) ≤
      w (P.coeff i) / archSum P w := by
  classical
  have hp : P ≠ 0 := by rintro rfl; simp at hi
  have ha : ∀ u : InfinitePlace K, u (P.coeff i) ≤ archSum P u := fun u =>
    Finset.single_le_sum (f := fun j => u (P.coeff j))
      (fun j _ => u.val.nonneg _) (mem_support_iff.mpr hi)
  have h₁ := gauss_log_support hp
  have h₂ := FinitePlace.hasFiniteMulSupport hi
  let S := h₁.toFinset ∪ h₂.toFinset
  have hs₁ : h₁.toFinset ⊆ S := Finset.subset_union_left
  have hs₂ : h₂.toFinset ⊆ S := Finset.subset_union_right
  have hfin : (∑ v ∈ S, log (v (P.coeff i))) ≤ ∑ v ∈ S, log (gauss v P) :=
    Finset.sum_le_sum fun v _ => log_le_log (v.val.pos hi) (le_gauss v P i)
  let f (u : InfinitePlace K) := log (u (P.coeff i)) - log (archSum P u)
  have havg : (Module.finrank ℚ K : ℝ) * (-coefficientHeight P) ≤
      ∑ u, (u.mult : ℝ) * f u := by
    have hn := (Nat.cast_pos.mpr Module.finrank_pos : 0 < (Module.finrank ℚ K : ℝ)).ne'
    simp only [f, archSum, mul_sub, Finset.sum_sub_distrib, coefficientHeight,
      finsum_eq_sum_of_support_toFinset_subset _ h₁ hs₁, mul_neg, mul_div_cancel₀ _ hn]
    linarith only [hfin, determinant_product_formula hi S hs₂]
  have h := one_place_deficit f 0 _ (fun u => sub_nonpos.mpr (log_le_log (u.val.pos hi) (ha u)))
    havg w
  have hpw : 0 < w (P.coeff i) := w.val.pos hi
  rw [← le_log_iff_exp_le (div_pos hpw (archSum_pos hp w)),
    log_div hpw.ne' (archSum_pos hp w).ne']
  simpa only [f, zero_sub, neg_neg] using h

/-- After division by the archimedean coefficient sum, every nonzero
coefficient of the plane equation has this explicit lower bound. -/
theorem normalized_plane_coefficient_lower {G : Polynomial (K[X])} {L i j : ℕ}
    (hL : ∀ k, (G.coeff k).natDegree ≤ L) (hij : (G.coeff i).coeff j ≠ 0)
    (w : InfinitePlace K) :
    exp (-((Module.finrank ℚ K : ℝ) * planeCoefficientHeight G)) ≤
      w ((G.coeff i).coeff j) /
        (∑ s ∈ G.support, ∑ r ∈ (G.coeff s).support, w ((G.coeff s).coeff r)) := by
  have hj := (le_natDegree_of_mem_supp _ (mem_support_iff.mpr hij)).trans (hL i)
  have he := planeSpecialize_coeff (Nat.lt_succ_self L) hL i j (Nat.lt_succ_of_le hj)
  have h := coefficient_ratio_lower (he.trans_ne hij) w
  rw [coefficientHeight_planeSpecialize (Nat.lt_succ_self L) hL, he, archSum,
    planeSpecialize_coeff_sum (Nat.lt_succ_self L) hL] at h
  exact h

end Schinzel
