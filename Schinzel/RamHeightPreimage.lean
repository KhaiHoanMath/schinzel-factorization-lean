module

public import Schinzel.RamHeightLift

@[expose] public section

/-!
# Reassembling a lifted factor

The order-zero polynomial sets a common degree bound. The higher
layers contribute nothing to the leading coefficient.
-/

namespace Schinzel.Toric.Hensel
open Polynomial Finset

variable {K : Type*} [Field K] {F : PowerSeries K[X]}

theorem monic_preimage (h0 : (layer F 0).Monic)
    (hg : ∀ n, (layer F (n+1)).natDegree < (layer F 0).natDegree) :
    ∃ f : (PowerSeries K)[X], f.Monic ∧ arrange f = F := by
  let d := (layer F 0).natDegree
  let a (i : ℕ) : PowerSeries K := PowerSeries.mk fun r => (layer F r).coeff i
  let f := ∑ i ∈ range (d+1), monomial i (a i)
  have ha (i : ℕ) (hi : d < i) : a i = 0 := by
    apply PowerSeries.ext
    intro n
    rw [show a i = PowerSeries.mk _ from rfl,PowerSeries.coeff_mk,map_zero]
    apply coeff_eq_zero_of_natDegree_lt
    cases n with
    | zero => exact hi
    | succ n => exact (hg n).trans hi
  have he (i : ℕ) : f.coeff i = a i := by
    simp only [f,finsetSum_coeff,coeff_monomial,Finsupp.single_apply,sum_ite_eq',mem_range]
    split
    · rfl
    · exact (ha i (by omega)).symm
  refine ⟨f,monic_of_natDegree_le_of_coeff_eq_one d ?_ ?_,?_⟩
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => (he i).trans (ha i hi)
  · rw [he]
    apply PowerSeries.ext
    intro r
    simp only [a,PowerSeries.coeff_mk,PowerSeries.coeff_one]
    cases r with
    | zero => exact h0.coeff_natDegree
    | succ r =>
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      exact coeff_eq_zero_of_natDegree_lt (hg r)
  · apply PowerSeries.ext
    intro n
    ext i
    change (layer (arrange f) n).coeff i = _
    rw [coeff_layer,he]
    exact PowerSeries.coeff_mk _ _

theorem arrange_injective : Function.Injective (arrange (K := K)) := by
  intro f g he
  ext i n
  rw [← coeff_layer,← coeff_layer,he]

end Schinzel.Toric.Hensel
