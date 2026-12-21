module

public import Schinzel.FibreApproxSize

@[expose] public section

/-!
# An elementary upper bound for the Fourier tail constant

Estimate both halves of the reciprocal square sum by telescoping.
-/

namespace Schinzel
open Finset Real Filter

theorem fibre_fourier_constant_le : fibreFourierConstant ≤ 4 := by
  let f (n : ℕ) := (1:ℝ)/(n:ℝ)^2
  have hs : Summable f := Real.summable_one_div_nat_pow.mpr (by decide)
  have ht := (summable_nat_add_iff 1).mpr hs
  have hb (n : ℕ) : (∑ i ∈ range n, f (i+1)) ≤ 2 - 2 / ((n:ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
        rw [sum_range_succ,Nat.cast_succ]
        refine (add_le_add ih le_rfl).trans ?_
        unfold f
        rw [Nat.cast_succ]
        field_simp
        nlinarith
  have h : (∑' n : ℕ, f (n+1)) ≤ 2 := by
    apply le_of_tendsto ht.hasSum.tendsto_sum_nat
    exact Eventually.of_forall fun n => (hb n).trans (sub_le_self _ (by positivity))
  have hsum : HasSum (fun n : ℤ => (1:ℝ)/(n:ℝ)^2)
      ((∑' n, f n) + ∑' n : ℕ, f (n+1)) := by
    apply HasSum.of_nat_of_neg_add_one
    · simpa [f] using hs.hasSum
    · convert ht.hasSum using 1
      funext n
      unfold f
      push_cast
      ring
  unfold fibreFourierConstant
  rw [hsum.tsum_eq,hs.tsum_eq_zero_add]
  have h₀ : f 0 = 0 := by simp [f]
  linarith

theorem fibre_fourier_constant_exp {S : ℝ} (hS : 12 ≤ S) :
    2*fibreFourierConstant ≤ exp S := by
  linarith [fibre_fourier_constant_le, Real.add_one_le_exp S]

end Schinzel
