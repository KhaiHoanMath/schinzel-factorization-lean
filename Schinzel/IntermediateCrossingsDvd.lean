module

public import Schinzel.IntermediateAJReduction

@[expose] public section

/-!
# Descent of normal crossings to factors

At the least exponent of the product, take a nonzero summand in
the convolution. Additivity of each partial order of vanishing
shows that the first exponent in this pair is least for the factor.
-/

namespace Schinzel.Toric
open MvPowerSeries

variable {σ L : Type*} [Field L]

theorem NormalCrossings.of_dvd {f g : MvPowerSeries σ L}
    (hg : NormalCrossings g) (hd : f ∣ g) : NormalCrossings f := by
  classical
  obtain ⟨b,rfl⟩ := hd
  obtain ⟨n,u,hu,he⟩ := hg
  have hc : coeff n (f*b) ≠ 0 := by
    rw [he,coeff_monomial_mul,ite_eq_left le_rfl,tsub_self,one_mul,
      coeff_zero_eq_constantCoeff_apply]
    exact (hu.map constantCoeff).ne_zero
  rw [coeff_mul] at hc
  obtain ⟨⟨i,j⟩,hij,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have he' : i+j = n := Finset.mem_antidiagonal.mp hij
  obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp h
  refine normalCrossings_of_least hi fun m hm s => ?_
  let w : σ → ℕ := Pi.single s 1
  have hle := add_le_add (weightedOrder_le w hm) (weightedOrder_le w hj)
  rw [← weightedOrder_mul,he,weightedOrder_mul,weightedOrder_monomial_of_ne_zero w one_ne_zero]
    at hle
  have hk := le_trans le_self_add hle
  rw [← Nat.cast_add,← he',map_add] at hk
  have ht := Nat.cast_le.mp hk
  simp only [w,Finsupp.weight_single_one_apply] at ht
  exact Nat.le_of_add_le_add_right ht

end Schinzel.Toric
