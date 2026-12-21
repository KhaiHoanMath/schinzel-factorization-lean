module

public import Schinzel.WittAsymptotic

/-!
# Contacts left after removing simple good primes

The finite part of the excess of a critical value `x` counts each
order `k > 0` with weight `k - 1`. A contact of order at least two
therefore costs at most twice its excess. The omitted simple contacts
can be restored at the bad primes by paying for each such prime once.

All weights below are divided by the absolute degree. Summing these
normalized inequalities over conjugates is the convention of Section 3.
-/

@[expose] public section

namespace Schinzel.Witt.ArithmeticPlaces

open NumberField Real

noncomputable section
variable {K : Type*} [Field K] [NumberField K]

/-- Weight of the finite contacts with `1` at the indicated places. -/
def contactWeight (x : K) (T : Finset (FinitePlace K)) : ℝ :=
  (∑ v ∈ T, max ((primeOrder v (x-1) : ℝ) * primeStep v) 0) / degree K

/-- The contribution at infinity, including multiplicity two at complex places. -/
def archContact (x : K) : ℝ :=
  (∑ v : InfinitePlace K, v.mult * max (-log (v (x-1))) 0) / degree K

/-- Each bad prime contributes once, regardless of the contact order. -/
def badWeight (B : Finset (FinitePlace K)) : ℝ :=
  (∑ v ∈ B, primeStep v) / degree K

theorem contactWeight_nonneg (x : K) (T : Finset (FinitePlace K)) :
    0 ≤ contactWeight x T :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) degree_pos.le

theorem archContact_nonneg (x : K) : 0 ≤ archContact x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) degree_pos.le

theorem badWeight_nonneg (B : Finset (FinitePlace K)) : 0 ≤ badWeight B :=
  div_nonneg (Finset.sum_nonneg fun v _ ↦ (primeStep_pos v).le) degree_pos.le

private theorem order_weight {k : ℤ} {w : ℝ} (hw : 0 < w)
    (bad : Prop) [Decidable bad] (hs : k = 1 → bad) :
    max ((k:ℝ)*w) 0 ≤ 2*max (max ((k:ℝ)*w) 0 - w) 0 + if bad then w else 0 := by
  have hb : 0 ≤ if bad then w else 0 := by split <;> linarith
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast hk
    rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hk' hw.le)]
    exact add_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hb
  by_cases h : k = 1
  · rw [ite_eq_left (hs h), h, Int.cast_one, one_mul, max_eq_left hw.le]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (le_max_right _ _))
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hkw := mul_le_mul_of_nonneg_right hk' hw.le
  rw [max_eq_left (show 0 ≤ (k:ℝ)*w by linarith only [hw, hkw])]
  linarith only [hkw, hb, le_max_left ((k:ℝ)*w-w) 0]


/-- At the surviving finite primes a simple contact can occur only at a
bad prime. The finite sets need not contain the whole support. Both
copies of the archimedean contribution remain available. -/
theorem contactWeight_le {x : K} (hx : x ≠ 0)
    (T B : Finset (FinitePlace K))
    (hs : ∀ v ∈ T, primeOrder v (x-1) = 1 → v ∈ B) :
    contactWeight x T + 2*archContact x ≤
      2 * (height (x-1) - numeratorRadical (x-1)) + badWeight B := by
  classical
  by_cases hy : x-1 = 0
  · simpa [contactWeight, archContact, hy, primeOrder, height, numeratorRadical]
      using (badWeight_nonneg B)
  let p := fun v : FinitePlace K ↦ max ((primeOrder v (x-1) : ℝ) * primeStep v) 0
  let e := fun v : FinitePlace K ↦ max (p v - primeStep v) 0
  let S := support hx hy
  have he : (∑ v ∈ T, e v) ≤ ∑ v ∈ S, e v := by
    have hz : ∑ v ∈ T ∩ S, e v = ∑ v ∈ T, e v := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro v hv hn
      have hu : v (x-1) = 1 := by
        by_contra h
        exact hn (Finset.mem_inter.mpr ⟨hv, (Set.Finite.mem_toFinset _).mpr (.inr h)⟩)
      simp [e, p, ← primeOrder_log v hy, hu, (primeStep_pos v).le]
    rw [← hz]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ ↦ le_max_right _ _)
  have hb : (∑ v ∈ T, if v ∈ B then primeStep v else 0) ≤ ∑ v ∈ B, primeStep v := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun v hv ↦ (Finset.mem_filter.mp hv).2) (fun v _ _ ↦ (primeStep_pos v).le)
  have ht : (∑ v ∈ T, p v) ≤ 2 * (∑ v ∈ S, e v) + ∑ v ∈ B, primeStep v := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) hb)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hv ↦ order_weight (primeStep_pos v) (v ∈ B) (hs v hv)
  have hEq : height (x-1) - numeratorRadical (x-1) =
      archContact x + (∑ v ∈ S, e v)/degree K := by
    rw [← excess_eq_height_sub hx hy]
    change mean (weight S) (fun i ↦ (row S hx hy i).excess) = _
    rw [mean_eq, add_div]
    have hi (v : InfinitePlace K) :
        (infinite v hx hy).excess = max (-log (v (x-1))) 0 := by
      simp [Place.excess, Place.step, Place.J, Place.M, infinite]
    simp only [row, hi]
    rw [Finset.sum_coe_sort S (fun v ↦ (finite v hx hy).excess)]
    rfl
  rw [hEq]
  refine (add_le_add_left (div_le_div_of_nonneg_right ht degree_pos.le)
    (2 * archContact x)).trans_eq ?_
  unfold badWeight
  ring

/-- Any finite set of positive orders is bounded by the absolute height.
The same assertion applies to the transverse derivative and to the
first nonzero moment when the critical value is one. -/
theorem finite_log_le_height (T : Finset (FinitePlace K)) (z : K) :
    (∑ v ∈ T, max 0 (-log (v z))) / degree K ≤ height z := by
  classical
  by_cases hz : z = 0
  · simp [hz, height]
  let S := T ∪ (FinitePlace.hasFiniteMulSupport (inv_ne_zero hz)).toFinset
  have hs : Function.support (fun v : FinitePlace K ↦ Real.posLog (v z⁻¹)) ⊆ (S : Set _) := by
    intro v hv
    apply Finset.mem_union.mpr
    right
    apply (Set.Finite.mem_toFinset _).mpr
    rw [Function.mem_support] at hv
    exact fun he ↦ hv (by simp [show v z⁻¹ = 1 from he])
  have he (v : FinitePlace K) : Real.posLog (v z⁻¹) = max 0 (-log (v z)) := by
    rw [map_inv₀, posLog_def, Pi.sup_apply, Pi.zero_apply, log_inv]
  rw [height, ← Height.logHeight₁_inv, NumberField.logHeight₁_eq,
    finsum_eq_sum_of_support_subset _ hs]
  apply div_le_div_of_nonneg_right _ degree_pos.le
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) ?_
  simp only [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ ↦ le_max_left _ _)

/-- Summation of the local inequality for one group of roots assigned
to the same critical point. The term `-log (v (x-1))` occurs only once
per place. The estimate is valid also for `x = 1`, with `log 0 = 0`. -/
theorem grouped_contact_le {x : K} (hx : x ≠ 0)
    (T B : Finset (FinitePlace K))
    (hs : ∀ v ∈ T, primeOrder v (x-1) = 1 → v ∈ B)
    (z : K) (cost budget : FinitePlace K → ℝ)
    (h : ∀ v ∈ T, cost v ≤ budget v + max 0 (-log (v z)) - log (v (x-1))) :
    (∑ v ∈ T, cost v) / degree K + 2*archContact x ≤
      (∑ v ∈ T, budget v) / degree K + height z +
        2 * (height (x-1) - numeratorRadical (x-1)) + badWeight B := by
  have hv (v : FinitePlace K) : -log (v (x-1)) = (primeOrder v (x-1) : ℝ) * primeStep v := by
    by_cases hy : x-1 = 0
    · simp [hy, primeOrder]
    exact primeOrder_log v hy
  have hb : (∑ v ∈ T, cost v) / degree K ≤
      (∑ v ∈ T, budget v) / degree K + (∑ v ∈ T, max 0 (-log (v z))) / degree K +
        contactWeight x T := by
    unfold contactWeight
    rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ degree_pos.le
    refine Finset.sum_le_sum fun v hv' ↦ (h v hv').trans ?_
    rw [sub_eq_add_neg, hv v]
    exact add_le_add_right (le_max_left _ _) _
  linarith only [hb, finite_log_le_height T z, contactWeight_le hx T B hs]

end
end Schinzel.Witt.ArithmeticPlaces
