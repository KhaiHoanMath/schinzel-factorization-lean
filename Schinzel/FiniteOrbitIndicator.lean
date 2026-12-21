module

public import Schinzel.FiniteContactDescent
public import Schinzel.RelativeNorm
public import Mathlib.NumberTheory.NumberField.ClassNumber

@[expose] public section

/-!
# Isolating one finite place

A generator of the class-number power of a prime ideal is a unit
away from this prime. Taking its norm to the rationals allows us to
measure the entire contribution in another number field.
-/

namespace Schinzel.FiniteContact
open NumberField Real Module
open scoped nonZeroDivisors

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem indicator (w : FinitePlace K) :
    ∃ x : 𝓞 K, x ≠ 0 ∧ w x < 1 ∧ ∀ v : FinitePlace K, v ≠ w → v x = 1 := by
  let P := w.maximalIdeal.asIdeal
  let n := classNumber K
  have hP : P ≠ 0 := w.maximalIdeal.ne_bot
  let I : (Ideal (𝓞 K))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero hP⟩
  have hp : (P ^ n).IsPrincipal := by
    refine (ClassGroup.mk0_eq_one_iff (pow_mem I.property n)).mp ?_
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,hx⟩ := Submodule.IsPrincipal.principal (P ^ n)
  change P ^ n = Ideal.span {x} at hx
  have hm (v : FinitePlace K) : v (x : K) < 1 ↔ P ^ n ≤ v.maximalIdeal.asIdeal := by
    rw [hx, Ideal.span_singleton_le_iff_mem, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal x
  refine ⟨x,?_,(hm w).mpr (Ideal.pow_le_self (classNumber_ne_zero K)),?_⟩
  · intro he
    apply pow_ne_zero n hP
    rw [hx, he, Ideal.span_singleton_eq_bot.mpr rfl]
    rfl
  intro v hv
  apply le_antisymm
  · rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal x
  apply not_lt.mp
  intro h
  apply hv
  apply FinitePlace.maximalIdeal_injective
  exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.IsMaximal.eq_of_le
    w.maximalIdeal.isMaximal Ideal.IsPrime.ne_top' (Ideal.IsPrime.le_of_pow_le ((hm v).mp h))).symm


theorem indicator_sum (w : FinitePlace K) (S : Finset (FinitePlace L))
    (x : 𝓞 K) (hx : x ≠ 0) (_hw : w x < 1)
    (hv : ∀ v : FinitePlace K, v ≠ w → v x = 1) :
    (∑ v ∈ S, -log (v (algebraMap ℚ L (Algebra.norm ℚ (x:K))))) ≤
      (finrank ℚ L:ℝ) * (-log (w x)) := by
  classical
  have hx' : (x:K) ≠ 0 := by exact_mod_cast hx
  have he := finite_log_norm hx'
  rw [finsum_eq_single _ w (fun v h ↦ by rw [hv v h, log_one])] at he
  let y := algebraMap ℚ L (Algebra.norm ℚ (x:K))
  have hy : y ≠ 0 := (map_ne_zero _).mpr (Algebra.norm_ne_zero_iff.mpr hx')
  have hle (v : FinitePlace L) : v y ≤ 1 := by
    unfold y
    rw [← Algebra.coe_norm_int, map_intCast]
    exact FiniteJet.integral_int (v := v.val) v.add_le _
  let T := S ∪ (FinitePlace.hasFiniteMulSupport hy).toFinset
  have hT : Function.support (fun v : FinitePlace L ↦ log (v y)) ⊆ (T : Set _) := by
    intro v hv
    apply Finset.mem_union.mpr
    right
    apply (Set.Finite.mem_toFinset _).mpr
    exact fun h ↦ hv (by simp [show v y = 1 from h])
  calc
    _ ≤ ∑ v ∈ T, -log (v y) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      exact fun v _ _ ↦ neg_nonneg.mpr (log_nonpos (v.val.nonneg _) (hle v))
    _ = _ := by
      rw [Finset.sum_neg_distrib, ← finsum_eq_sum_of_support_subset _ hT,
        finite_log_norm hy, he, neg_neg, neg_neg]
      unfold y
      rw [Algebra.norm_algebraMap, Rat.cast_pow, abs_pow, log_pow]

end Schinzel.FiniteContact
