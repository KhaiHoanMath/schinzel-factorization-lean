module

public import Schinzel.GridSamplingArc

@[expose] public section

/-!
# Occupancy throughout a short motion

If the final angles are separated and each point moves by at most
C grid spacings, a short arc at any intermediate time contains at
most ⌈1 + 2C⌉ points. The argument uses ordinary real coordinates.
-/

namespace Schinzel.Grid
open Finset
variable {ι : Type*} {s : Finset ι} {x y : ι → ℝ} {M C : ℝ} {R : ℕ}

theorem separated_card (hM : 0 ≤ M)
    (hs : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → 1 ≤ M * |x i - x k|)
    (hr : ∀ i ∈ s, ∀ k ∈ s, M * |x i - x k| < R) : s.card ≤ R := by
  classical
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨l, hl, hmin⟩ := exists_min_image s x h
  let f (i : ι) := ⌊M * (x i - x l)⌋₊
  have hf (i : ι) (hi : i ∈ s) :
      (f i : ℝ) ≤ M * (x i - x l) ∧ M * (x i - x l) < f i + 1 :=
    ⟨Nat.floor_le (mul_nonneg hM (sub_nonneg.mpr (hmin i hi))), Nat.lt_floor_add_one _⟩
  have hsub : s.image f ⊆ range R := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    have he := hr i hi l hl
    rw [abs_of_nonneg (sub_nonneg.mpr (hmin i hi))] at he
    exact mem_range.mpr (Nat.cast_lt.mp ((hf i hi).1.trans_lt he))
  have hinj : Set.InjOn f ↑s := by
    intro i hi k hk he
    by_contra hne
    have hb := hs i hi k hk hne
    have hd : M * |x i - x k| < 1 := by
      obtain ⟨hi₁, hi₂⟩ := hf i hi
      obtain ⟨hk₁, hk₂⟩ := hf k hk
      rw [he] at hi₁ hi₂
      rw [← abs_of_nonneg hM, ← abs_mul, abs_lt]
      constructor <;> linarith only [hi₁, hi₂, hk₁, hk₂]
    exact hd.not_ge hb
  rw [← card_image_of_injOn hinj]
  exact (card_le_card hsub).trans_eq (card_range R)

theorem arcOccupancy_of_scaled_separation (hM : 0 ≤ M) (hR : 0 < R)
    (hs : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → 1 ≤ (R : ℝ) * M * |x i - x k|) :
    ArcOccupancy s x M R := by
  intro t ht hd
  refine separated_card (mul_nonneg (Nat.cast_nonneg R) hM)
    (fun i hi k hk => hs i (ht hi) k (ht hk)) (fun i hi k hk => ?_)
  rw [mul_assoc]
  exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hR) (hd i hi k hk)

theorem arcOccupancy_shift (hM : 0 ≤ M)
    (hs : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → 1 ≤ M * |y i - y k|)
    (hr : 1 + 2*C ≤ R) (h : ∀ i ∈ s, M * |x i - y i| ≤ C) :
    ArcOccupancy s x M R := by
  intro t ht hd
  refine separated_card hM (fun i hi k hk => hs i (ht hi) k (ht hk)) (fun i hi k hk => ?_)
  have h₁ : |y i - y k| ≤ |x i - y i| + |x i - x k| + |x k - y k| := by
    rw [abs_sub_comm (x i) (y i)]
    exact (abs_sub_le _ (x k) _).trans (add_le_add (abs_sub_le _ (x i) _) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left h₁ hM, h i (ht hi), h k (ht hk), hd i hi k hk, hr]

theorem pathTurn_shift {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hM : 0 ≤ M)
    (h : ∀ i ∈ s, M * |x i - y i| ≤ C) :
    ∀ i ∈ s, M * |pathTurn x y t i - y i| ≤ C := by
  intro i hi
  rw [show pathTurn x y t i - y i = (1-t) * (x i - y i) by unfold pathTurn; ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), mul_left_comm]
  exact (mul_le_of_le_one_left (mul_nonneg hM (abs_nonneg _))
    (sub_le_self _ ht.1)).trans (h i hi)

theorem pathTurn_span {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : ∀ i ∈ s, ∀ k ∈ s, |x i - x k| ≤ 1)
    (hy : ∀ i ∈ s, ∀ k ∈ s, |y i - y k| ≤ 1) :
    ∀ i ∈ s, ∀ k ∈ s, |pathTurn x y t i - pathTurn x y t k| ≤ 1 := by
  intro i hi k hk
  rw [show pathTurn x y t i - pathTurn x y t k =
    (1-t) * (x i - x k) + t * (y i - y k) by unfold pathTurn; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  linarith only [mul_le_mul_of_nonneg_left (hx i hi k hk) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (hy i hi k hk) ht.1]

end Schinzel.Grid
