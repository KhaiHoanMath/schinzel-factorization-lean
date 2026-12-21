module

public import Schinzel.Grid
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Counting points in short arcs

Angles are measured in turns. Occupancy counts every index, even when
several indices represent the same point. The real interval near either
end of a period is treated separately in the kernel bound.
-/

noncomputable section
namespace Schinzel.Grid
open Finset

variable {ι : Type*} {x : ι → ℝ} {s : Finset ι} {M : ℝ} {R : ℕ}

/-- Every set of diameter less than 1/M has at most R indices. -/
def ArcOccupancy (s : Finset ι) (x : ι → ℝ) (M : ℝ) (R : ℕ) : Prop :=
  ∀ t : Finset ι, t ⊆ s →
    (∀ i ∈ t, ∀ k ∈ t, M * |x i - x k| < 1) → t.card ≤ R

theorem arcOccupancy_of_separated
    (h : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → 1 ≤ M * |x i - x k|) :
    ArcOccupancy s x M 1 := by
  intro t ht hd
  exact card_le_one.mpr fun i hi k hk =>
    Classical.byContradiction fun hn => (hd i hi k hk).not_ge (h i (ht hi) k (ht hk) hn)

def binWeight (M c y : ℝ) : ℝ := 1 / ((⌊M * |y - c|⌋₊ : ℝ) + 1) ^ 2

theorem binWeight_nonneg (M c y : ℝ) : 0 ≤ binWeight M c y := by
  unfold binWeight
  positivity

private theorem sum_weight_range (N : ℕ) :
    (∑ n ∈ range N, 1 / ((n : ℝ) + 1)^2) ≤ 2 := by
  suffices (∑ n ∈ range N, 1 / ((n : ℝ) + 1)^2) + 2 / (N + 1 : ℝ) ≤ 2 by
    exact le_trans (le_add_of_nonneg_right (by positivity)) this
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_succ, add_assoc]
    refine le_trans (add_le_add le_rfl ?_) ih
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) N]

private theorem sum_weight_card (S : Finset ι) (f : ι → ℕ)
    (h : ∀ n, (S.filter fun i => f i = n).card ≤ R) :
    (∑ i ∈ S, 1 / ((f i : ℝ) + 1)^2) ≤ 2 * (R : ℝ) := by
  let N := S.sup f + 1
  have hr : ∀ i ∈ S, f i ∈ range N :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  rw [← sum_fiberwise_of_maps_to hr]
  calc
    _ ≤ ∑ n ∈ range N, 1 / ((n : ℝ) + 1)^2 * (R : ℝ) := by
      refine sum_le_sum fun n _ => ?_
      calc
        _ = ∑ _i ∈ S with f _i = n, 1 / ((n : ℝ) + 1)^2 := by
          exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h n)) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_weight_range N) (Nat.cast_nonneg _)

/-- Summation of the inverse-square bound on the bins around any centre. -/
theorem ArcOccupancy.sum_binWeight (h : ArcOccupancy s x M R) (hM : 0 < M) (c : ℝ) :
    (∑ i ∈ s, binWeight M c (x i)) ≤ 4 * (R : ℝ) := by
  classical
  let f := fun i => ⌊M * |x i - c|⌋₊
  have aux (t : Finset ι) (ht : t ⊆ s)
      (he : ∀ i ∈ t, ∀ k ∈ t, |x i - x k| = |(|x i - c| - |x k - c|)|) :
      (∑ i ∈ t, binWeight M c (x i)) ≤ 2 * (R : ℝ) := by
    refine sum_weight_card t f fun n => h _ ((filter_subset _ _).trans ht) ?_
    intro i hi k hk
    obtain ⟨hit, ein⟩ := mem_filter.mp hi
    obtain ⟨hkt, ekn⟩ := mem_filter.mp hk
    have hbin (j : ι) (hj : f j = n) :
        (n : ℝ) ≤ M * |x j - c| ∧ M * |x j - c| < n + 1 := by
      rw [← hj]
      exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
    rw [he i hit k hkt, ← abs_of_pos hM, ← abs_mul, mul_sub, abs_lt]
    constructor <;> linarith only [(hbin i ein).1, (hbin i ein).2, (hbin k ekn).1, (hbin k ekn).2]
  have hl := aux (s.filter fun i => c ≤ x i) (filter_subset _ _) (by
    intro i hi k hk
    rw [abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hi).2),
      abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hk).2), sub_sub_sub_cancel_right])
  have hr := aux (s.filter fun i => ¬c ≤ x i) (filter_subset _ _) (by
    intro i hi k hk
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (mem_filter.mp hi).2)),
      abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (mem_filter.mp hk).2)), neg_sub_neg,
      sub_sub_sub_cancel_right, abs_sub_comm])
  rw [← sum_filter_add_sum_filter_not s (fun i => c ≤ x i)]
  linarith only [hl, hr]

end Schinzel.Grid
