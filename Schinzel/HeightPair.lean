module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# A height bound from two integral coordinates

Use a projective representative whose coordinates are integral at
every finite place. Each infinite place contributes at most the common
bound raised to the multiplicity of that place. The coordinates need
not generate the unit ideal.
-/

namespace Schinzel
open NumberField
variable {E : Type*} [Field E] [NumberField E]

theorem mulHeight_pair_le {x y : E} {B : ℝ} (hy : y ≠ 0) (hb : 0 ≤ B)
    (ha : ∀ σ : E →+* ℂ, ‖σ y‖ ≤ B ∧ ‖σ x‖ ≤ B)
    (hn : ∀ v : AbsoluteValue E ℝ, IsNonarchimedean v → v y ≤ 1 ∧ v x ≤ 1) :
    Height.mulHeight ![x, y] ≤ B ^ Module.finrank ℚ E := by
  classical
  have hfin : (∏ᶠ v : FinitePlace E, ⨆ i, v (![x, y] i)) ≤ 1 := by
    rw [finprod_def]
    split
    · refine Finset.prod_le_one₀
        (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v ![x, y]) ?_
      intro v _
      have h := hn v.val (FinitePlace.add_le v)
      apply ciSup_le
      intro i
      fin_cases i
      · exact h.2
      · exact h.1
    · exact le_rfl
  have hinf (v : InfinitePlace E) : (⨆ i, v (![x, y] i)) ≤ B := by
    apply ciSup_le
    intro i
    rw [← InfinitePlace.norm_embedding_eq]
    fin_cases i
    · exact (ha v.embedding).2
    · exact (ha v.embedding).1
  have hbound : (∏ v : InfinitePlace E, (⨆ i, v (![x, y] i)) ^ v.mult) ≤
      ∏ v : InfinitePlace E, B ^ v.mult := by
    apply Finset.prod_le_prod₀
    · exact fun v _ => pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v ![x, y]) _
    · exact fun v _ => pow_le_pow_left₀
        (Real.iSup_nonneg_of_nonnegHomClass v ![x, y]) (hinf v) _
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at hbound
  rw [NumberField.mulHeight_eq (by simp [hy])]
  exact (mul_le_mul hbound hfin
    (finprod_nonneg fun v : FinitePlace E => Real.iSup_nonneg_of_nonnegHomClass v ![x, y])
    (pow_nonneg hb _)).trans_eq (mul_one _)

theorem mulHeight_power_pair {x y : E} {g : ℕ} {B : ℝ} (hy : y ≠ 0) (hb : 1 ≤ B)
    (ha : ∀ σ : E →+* ℂ, ‖σ y‖ ≤ B ∧ ‖σ (x ^ g * y)‖ ≤ B)
    (hn : ∀ v : AbsoluteValue E ℝ, IsNonarchimedean v → v y ≤ 1 ∧ v (x ^ g * y) ≤ 1) :
    Height.mulHeight₁ x ^ g ≤ B ^ Module.finrank ℚ E := by
  rw [← Height.mulHeight₁_pow, ← mul_div_cancel_right₀ (x ^ g) hy,
    Height.mulHeight₁_div_eq_mulHeight]
  exact mulHeight_pair_le hy (zero_le_one.trans hb) ha hn

end Schinzel
