module

public import Schinzel.ArchEmbedding
public import Schinzel.OnePlaceConjugates

@[expose] public section

/-!
# Heights for the archimedean budget

The height used below is the absolute logarithmic height. We separate
the dependence on a rational coefficient, an integer weight, and an
integer exponent. Thus the cost of a derivative in a short direction
is logarithmic in the size of its entries.
-/

namespace Schinzel.Arch
open Real NumberField Module Finset

variable {L : Type*} [Field L] [NumberField L] {ι : Type*}

theorem height_sum (s : Finset ι) (v : ι → L) :
    pointHeight (∑ i ∈ s, v i) ≤ log s.card + ∑ i ∈ s, pointHeight (v i) := by
  have h := Height.logHeight₁_sum_le s v
  rw [totalWeight_eq_finrank] at h
  simp only [pointHeight,← sum_div]
  rw [div_le_iff₀ (by exact_mod_cast finrank_pos),add_mul,
    div_mul_cancel₀ _ (by exact_mod_cast finrank_pos.ne'),mul_comm (log _)]
  exact h

theorem height_mul (x y : L) :
    pointHeight (x*y) ≤ pointHeight x + pointHeight y := by
  rw [pointHeight,pointHeight,pointHeight,← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (by positivity)

theorem height_zpow (x : L) (n : ℤ) :
    pointHeight (x^n) = n.natAbs * pointHeight x := by
  rw [pointHeight,Height.logHeight₁_zpow,mul_div_assoc,pointHeight]

theorem height_int (L : Type*) [Field L] [NumberField L] (n : ℤ) :
    pointHeight (n:L) = log⁺ ‖n‖ := by
  have hv (v : FinitePlace L) : log⁺ (v (n:L)) = 0 := by
    rw [posLog_eq_zero_iff,FinitePlace.coe_apply,abs_of_nonneg (v.val.nonneg _)]
    exact (show IsNonarchimedean v.val from FinitePlace.add_le v).apply_intCast_le_one
      (map_zero_le v.val 1) (map_one v.val) (map_neg_eq_map v.val)
  rw [pointHeight,NumberField.logHeight₁_eq]
  simp only [hv,finsum_zero,add_zero,InfinitePlace.map_intCast,← sum_mul,← Nat.cast_sum,
    InfinitePlace.sum_mult_eq]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast finrank_pos.ne')

noncomputable def rationalCost (q : ℚ) : ℝ :=
  log⁺ ‖q.num‖ + log⁺ ‖(q.den:ℤ)‖

theorem rationalCost_nonneg (q : ℚ) : 0 ≤ rationalCost q :=
  add_nonneg posLog_nonneg posLog_nonneg

theorem height_rational (L : Type*) [Field L] [NumberField L] (q : ℚ) :
    pointHeight (algebraMap ℚ L q) ≤ rationalCost q := by
  rw [show algebraMap ℚ L q = (q:L) by simp,
    Rat.cast_def,div_eq_mul_inv,← Int.cast_natCast]
  refine (height_mul _ _).trans ?_
  rw [height_int,show pointHeight ((q.den:ℤ):L)⁻¹ =
      pointHeight ((q.den:ℤ):L) by simp [pointHeight,Height.logHeight₁_inv],height_int]
  exact le_rfl

theorem height_sum_weighted {s : Finset ι} (v : ι → L) {e : ι → ℤ} {B : ℝ}
    (h : ∀ i ∈ s, log⁺ ‖e i‖ ≤ B) :
    pointHeight (∑ i ∈ s, v i * (e i:L)) ≤
      log s.card + (∑ i ∈ s, pointHeight (v i)) + s.card*B := by
  rw [add_assoc,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine (height_sum _ _).trans (add_le_add le_rfl (sum_le_sum (fun i hi => ?_)))
  refine (height_mul _ _).trans ?_
  rw [height_int]
  exact add_le_add le_rfl (h i hi)

end Schinzel.Arch
