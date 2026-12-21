module

public import Schinzel.GridSamplingAngular
public import Schinzel.GridSamplingSpacing
public import Schinzel.GridSamplingDual
public import Schinzel.GridSamplingResidue

@[expose] public section

/-!
# The cost of moving the original points to the grid

The new angles are in the interval [0,1]. A lifted argument of an
original point need not be in that interval. We divide the grid into
two halves to ensure that each interpolation stays in an interval of
length one. The estimates use no separation of the original points.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Real

variable {ι : Type*} {s : Finset ι} {x y : ι → ℝ} {M C : ℝ} {J R : ℕ}

def motionCost (J R : ℕ) (M x y : ℝ) (z : ℂ) : ℝ :=
  360 * (R : ℝ) * M * (J * ‖turnVelocity x y‖^2 + |log ‖z‖|)

theorem motionCost_nonneg (J R : ℕ) (hM : 0 ≤ M) (x y : ℝ) (z : ℂ) :
    0 ≤ motionCost J R M x y z := by unfold motionCost; positivity

theorem motion_dual_of_span (hM : 1 ≤ M) (hJ : (J : ℝ) ≤ 3 * M) (hR : 0 < R)
    (hsep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → 1 ≤ M * |y i - y k|)
    (hr : 1 + 2*C ≤ R) (h : ∀ i ∈ s, M * |x i - y i| ≤ C)
    (hx : ∀ i ∈ s, ∀ k ∈ s, |x i - x k| ≤ 1)
    (hy : ∀ i ∈ s, ∀ k ∈ s, |y i - y k| ≤ 1)
    (z : ι → ℂ) (hz : ∀ i ∈ s, z i ≠ 0)
    (hp : ∀ i ∈ s, z i = (‖z i‖ : ℂ) * unitTurn (x i)) (a : ℕ → ℂ) :
    ‖∑ j ∈ Icc 1 J, a j * ∑ i ∈ s, (unitTurn (y i)^j - fold (z i)^j)‖^2 ≤
      2 * (∑ i ∈ s, motionCost J R M (x i) (y i) (z i)) *
        ∑ j ∈ Icc 1 J, (j : ℝ) * ‖a j‖^2 := by
  have hm := zero_le_one.trans hM
  have ho (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ArcOccupancy s (pathTurn x y t) M R :=
    arcOccupancy_shift hm hsep hr (pathTurn_shift (Set.Ico_subset_Icc_self ht) hm h)
  have hs (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :=
    pathTurn_span (Set.Ico_subset_Icc_self ht) hx hy
  have ha := angular_dual ho hs hM hJ
  have hb := energy_to_dual
    (radial_fold_energy (arcOccupancy_shift hm hsep hr h) hx hM hJ hR z hz hp)
  have he (j : ℕ) :
      (∑ i ∈ s, (unitTurn (y i)^j - fold (z i)^j)) =
       (∑ i ∈ s, (unitTurn (y i)^j - unitTurn (x i)^j)) +
       ((∑ i ∈ s, unitTurn (x i)^j) - ∑ i ∈ s, fold (z i)^j) := by
    rw [sum_sub_distrib, sum_sub_distrib, sub_add_sub_cancel]
  refine (dual_add he ha hb a).trans_eq ?_
  simp only [motionCost, angularCost, ← mul_sum, sum_add_distrib]
  ring

theorem motion_dual (hM : 1 ≤ M) (hJ : (J : ℝ) ≤ 3 * M) (hR : 0 < R)
    (hsep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → 1 ≤ M * |y i - y k|)
    (hr : 1 + 2*C ≤ R) (h : ∀ i ∈ s, M * |x i - y i| ≤ C)
    (hshort : ∀ i ∈ s, |x i - y i| ≤ 1/4) (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ 1)
    (z : ι → ℂ) (hz : ∀ i ∈ s, z i ≠ 0)
    (hp : ∀ i ∈ s, z i = (‖z i‖ : ℂ) * unitTurn (x i)) (a : ℕ → ℂ) :
    ‖∑ j ∈ Icc 1 J, a j * ∑ i ∈ s, (unitTurn (y i)^j - fold (z i)^j)‖^2 ≤
      4 * (∑ i ∈ s, motionCost J R M (x i) (y i) (z i)) *
        ∑ j ∈ Icc 1 J, (j : ℝ) * ‖a j‖^2 := by
  classical
  let P (i : ι) := y i ≤ 1/2
  have aux (T : Finset ι) (ht : T ⊆ s) (b : ℝ)
      (hb : ∀ i ∈ T, b ≤ y i ∧ y i ≤ b+1/2) :=
    motion_dual_of_span (s := T) (x := x) (y := y) hM hJ hR
      (fun i hi k hk => hsep i (ht hi) k (ht hk)) hr (fun i hi => h i (ht hi))
      (by
        intro i hi k hk
        rw [abs_le]
        constructor <;> linarith only [hb i hi, hb k hk,
          abs_le.mp (hshort i (ht hi)), abs_le.mp (hshort k (ht hk))])
      (by
        intro i hi k hk
        rw [abs_le]
        constructor <;> linarith only [hb i hi, hb k hk])
      z (fun i hi => hz i (ht hi)) (fun i hi => hp i (ht hi))
  have h₁ := aux (s.filter P) (filter_subset _ _) 0 (by
    intro i hi
    obtain ⟨hi, hu⟩ := mem_filter.mp hi
    rw [zero_add]
    exact ⟨(hy _ hi).1, hu⟩)
  have h₂ := aux (s.filter fun i => ¬P i) (filter_subset _ _) (1/2) (by
    intro i hi
    obtain ⟨hi, hu⟩ := mem_filter.mp hi
    exact ⟨le_of_not_ge hu, (hy _ hi).2.trans (by norm_num)⟩)
  have he (j : ℕ) :
      (∑ i ∈ s, (unitTurn (y i)^j - fold (z i)^j)) =
      (∑ i ∈ s with P i, (unitTurn (y i)^j - fold (z i)^j)) +
      (∑ i ∈ s with ¬P i, (unitTurn (y i)^j - fold (z i)^j)) :=
    (sum_filter_add_sum_filter_not s P _).symm
  refine (dual_add he h₁ h₂ a).trans_eq ?_
  rw [← mul_add, sum_filter_add_sum_filter_not]
  ring

/-- The dual input for changing original points on a single sheet.
The map g need only be injective on that sheet. -/
theorem grid_motion_dual {B q : ℕ} [NeZero B] [NeZero q] {r : ZMod q}
    (hq : q ≤ B) (hR : 0 < R) (g : ι → ZMod B) (hg : Set.InjOn g s)
    (hres : ∀ i ∈ s, ((g i).val : ZMod q) = r) (hr : 1 + 2*C ≤ R)
    (h : ∀ i ∈ s, (B : ℝ) / q * |x i - gridTurn (g i)| ≤ C)
    (hshort : ∀ i ∈ s, |x i - gridTurn (g i)| ≤ 1/4)
    (z : ι → ℂ) (hz : ∀ i ∈ s, z i ≠ 0)
    (hp : ∀ i ∈ s, z i = (‖z i‖ : ℂ) * unitTurn (x i)) (a : ℕ → ℂ) :
    ‖∑ j ∈ Icc 1 (2*B/q), a j * ∑ i ∈ s, (ZMod.stdAddChar (g i)^j - fold (z i)^j)‖^2 ≤
      4 * (∑ i ∈ s, motionCost (2*B/q) R ((B : ℝ)/q) (x i) (gridTurn (g i)) (z i)) *
        ∑ j ∈ Icc 1 (2*B/q), (j : ℝ) * ‖a j‖^2 := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  have hM := (one_le_div hq').mpr (Nat.cast_le.mpr hq)
  have hJ : ((2*B/q : ℕ) : ℝ) ≤ 3 * ((B : ℝ) / q) := by
    rw [← mul_div_assoc, le_div_iff₀ hq']
    exact_mod_cast (Nat.div_mul_le_self (2*B) q).trans
      (Nat.mul_le_mul_right B (by decide : 2 ≤ 3))
  simp_rw [← unitTurn_grid]
  refine motion_dual (y := fun i => gridTurn (g i)) hM hJ hR ?_ hr h hshort ?_ z hz hp a
  · intro i hi k hk hne
    exact gridTurn_gap ((hres i hi).trans (hres k hk).symm) (fun he => hne (hg hi hk he))
  · intro i _
    exact ⟨div_nonneg (Nat.cast_nonneg _) hb.le,
      (div_le_one hb).mpr (Nat.cast_le.mpr (g i).val_lt.le)⟩

end Schinzel.Grid
