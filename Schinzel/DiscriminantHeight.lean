module

public import Schinzel.TruncationDiscriminant

@[expose] public section

/-!
# Normalized discriminant and coefficient height

Finite places carry the ideal-norm absolute values. Infinite places
carry multiplicity one or two. Both sums are divided by the absolute
degree of the field.
-/

noncomputable section
namespace Schinzel
open Polynomial NumberField Filter Real Function
variable {K : Type*} [Field K] [NumberField K]

theorem gauss_finite_support {P : K[X]} (hp : P ≠ 0) :
    HasFiniteMulSupport (fun v : FinitePlace K => gauss v P) := by
  have hf := P.support.finite_toSet.biUnion fun i hi =>
    FinitePlace.hasFiniteMulSupport (mem_support_iff.mp (Finset.mem_coe.mp hi))
  refine hf.subset fun v hv => ?_
  obtain ⟨i, hi⟩ := exists_eq_gauss v P
  have hn := (v.val.pos (leadingCoeff_ne_zero.mpr hp)).trans_le (le_gauss v P P.natDegree)
  rw [hi] at hn
  have hm : i ∈ P.support := mem_support_iff.mpr (v.val.pos_iff.mp hn)
  exact Set.mem_biUnion (Finset.mem_coe.mpr hm)
    (show v (P.coeff i) ≠ 1 from fun h => hv (hi.trans h))

/-- The coefficient height using the sum norm at infinity. -/
def coefficientHeight (P : K[X]) : ℝ :=
  ((∑ᶠ v : FinitePlace K, log (gauss v P)) +
   ∑ w : InfinitePlace K, (w.mult : ℝ) * log (∑ i ∈ P.support, w (P.coeff i))) /
    Module.finrank ℚ K

/-- The normalized finite discriminant sum for a squarefree polynomial. -/
def discriminantHeight (H : K[X]) : ℝ :=
  -(∑ᶠ v : FinitePlace K, log (v H.discr / gauss v H ^ (2 * (H.natDegree - 1)))) /
    Module.finrank ℚ K

theorem gauss_log_support {P : K[X]} (hp : P ≠ 0) :
    HasFiniteSupport (fun v : FinitePlace K => log (gauss v P)) :=
  (gauss_finite_support hp).subset fun v hv h => hv (by
    change gauss v P = 1 at h
    simp [h])

theorem discr_log_support {H : K[X]} (hh : H ≠ 0) (k : ℕ) :
    HasFiniteSupport (fun v : FinitePlace K => log (v H.discr / gauss v H ^ k)) := by
  by_cases hd : H.discr = 0
  · simp [hd, HasFiniteSupport, Function.support]
  refine ((FinitePlace.hasFiniteMulSupport hd).union (gauss_finite_support hh)).subset ?_
  intro v hv
  by_contra h
  have ha : v H.discr = 1 := Classical.byContradiction fun he => h (.inl he)
  have hb : gauss v H = 1 := Classical.byContradiction fun he => h (.inr he)
  exact hv (by simp [ha, hb])

/-- The normalized upper bound of §4.1. The roots of the divisor are
listed in the working number field, which may be a splitting field. -/
theorem discriminantHeight_le {d : ℕ} [NeZero d] (P H : K[X]) (hp : P ≠ 0)
    (hdv : H ∣ P) (z : Fin d → K) (hz : Function.Injective z) (hn : ∀ i, z i ≠ 0)
    (a : K) (ha : a ≠ 0) (he : H = C a * ∏ i, (X - C (z i))) :
    discriminantHeight H ≤ (d : ℝ) * log d + 2 * d * coefficientHeight P := by
  have hd : H.natDegree = d := by
    rw [he, natDegree_C_mul ha, root_product_degree, Fintype.card_fin]
  have hh := ne_zero_of_dvd_ne_zero hp hdv
  have h₁ := gauss_log_support hp
  have h₂ := discr_log_support hh (2 * (d - 1))
  obtain ⟨S, hS, hP, hH⟩ := ((factor_discriminant_bound P H hp hdv z hz hn a ha he).and
    ((eventually_ge_atTop h₁.toFinset).and (eventually_ge_atTop h₂.toFinset))).exists
  have hN : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  unfold discriminantHeight coefficientHeight
  rw [hd, finsum_eq_sum_of_support_toFinset_subset _ h₁ hP,
    finsum_eq_sum_of_support_toFinset_subset _ h₂ hH, ← mul_div_assoc,
    div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
  rw [mul_comm ((d : ℝ) * log d)]
  exact sub_le_iff_le_add.mp hS

end Schinzel
