module

public import Schinzel.FibrePatchCount
public import Schinzel.FibrePatchPartition

@[expose] public section

/-!
# Indices retained after the patch exclusions

A label must be present on the coarse disc and the angle must avoid
a margin of width 4η at both ends of its patch. The excluded pairs
are covered by coarse intervals with missing labels and endpoint
windows with all labels.
-/

noncomputable section
namespace Schinzel.Grid
open Real Set
open scoped Classical

def patchGridPairs (B J K n : ℕ) [NeZero B] (b : ℕ → ℕ) (d e η : ℝ) :
    Finset (Fin n × ZMod B) :=
  Finset.univ.filter fun a => ∃ p : Fin J × Fin K, a.1.val < n - b p.1.val ∧
    gridAngle a.2 ∈ patchInterior d e η p

variable {B J K n : ℕ} [NeZero B] {d e η : ℝ} {b : ℕ → ℕ}

theorem mem_patchGridPairs {a : Fin n × ZMod B} :
    a ∈ patchGridPairs B J K n b d e η ↔ ∃ p : Fin J × Fin K,
      a.1.val < n - b p.1.val ∧ gridAngle a.2 ∈ patchInterior d e η p := by
  simp [patchGridPairs]

private def windowGrid (B : ℕ) [NeZero B] (a t : ℝ) : Finset (ZMod B) :=
  Finset.univ.filter fun k => gridAngle k ∈ Icc a (a+t)

private theorem windowGrid_count (B : ℕ) [NeZero B] (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((windowGrid B a t).card : ℝ) ≤ B * t / (2*π) + 1 := by
  simpa only [add_sub_cancel_left] using fibre_grid_count (windowGrid B a t)
    (show a ≤ a+t from le_add_of_nonneg_right ht) (fun _ h => (Finset.mem_filter.mp h).2)

private def lostLabels (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => n - r ≤ j.val

private theorem lostLabels_card (n r : ℕ) : (lostLabels n r).card ≤ r := by
  have h : (lostLabels n r).image Fin.val ⊆ Finset.Ico (n-r) n := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
  have hc := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hc
  omega

private def coarseExclusion (B n : ℕ) [NeZero B] (b : ℕ → ℕ) (d : ℝ) (i : ℕ) :
    Finset (Fin n × ZMod B) :=
  lostLabels n (b i) ×ˢ windowGrid B (i*d) d

private def edgeExclusion (B n : ℕ) [NeZero B] (d e η : ℝ) (p : Fin J × Fin K) :
    Finset (Fin n × ZMod B) :=
  Finset.univ ×ˢ (windowGrid B (patchLeft d e p) (4*η) ∪
    windowGrid B (patchLeft d e p + e - 4*η) (4*η))

private theorem patch_complement_subset (hd : 0 < d) (he : 0 < e)
    (hde : K*e = d) (hj : J*d = 2*π) :
    (patchGridPairs B J K n b d e η)ᶜ ⊆
      (Finset.range J).biUnion (coarseExclusion B n b d) ∪
      (Finset.univ : Finset (Fin J × Fin K)).biUnion (edgeExclusion B n d e η) := by
  rintro ⟨j, k⟩ hk
  obtain ⟨p, h₁, h₂⟩ := patch_cover hd he hde hj (fibre_gridAngle_mem k)
  by_cases h : j.val < n - b p.1.val
  · have hbad : gridAngle k ∉ patchInterior d e η p :=
      fun h' => (Finset.mem_compl.mp hk) (mem_patchGridPairs.mpr ⟨p, h, h'⟩)
    refine Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩⟩))
    apply Finset.mem_union.mpr
    rcases le_total (gridAngle k) (patchLeft d e p + 4*η) with h₃ | h₃
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₃⟩)
    · have h₄ : patchLeft d e p + e - 4*η < gridAngle k :=
        lt_of_not_ge (fun h' => hbad ⟨h₃, h'⟩)
      exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₄.le, by linarith⟩)
  · obtain ⟨hl, hu⟩ := patchLeft_bounds he hde p
    refine Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr
      ⟨p.1.val, Finset.mem_range.mpr p.1.isLt, Finset.mem_product.mpr ⟨?_, ?_⟩⟩))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.trans h₁, by linarith⟩

private theorem biUnion_count {α β : Type*} [DecidableEq β] (T : Finset α) (f : α → Finset β)
    (g : α → ℝ) (h : ∀ i ∈ T, ((f i).card : ℝ) ≤ g i) :
    ((T.biUnion f).card : ℝ) ≤ ∑ i ∈ T, g i := by
  refine le_trans ?_ (Finset.sum_le_sum h)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr Finset.card_biUnion_le

/-- The first term charges missing labels at most once per coarse grid
angle. The second charges all labels at both ends of each patch. -/
theorem patchGridPairs_loss (n : ℕ) (b : ℕ → ℕ) (hd : 0 < d) (he : 0 < e)
    (hde : K*e = d) (hj : J*d = 2*π) (hη : 0 ≤ η) :
    ((patchGridPairs B J K n b d e η)ᶜ.card : ℝ) ≤
      (∑ i ∈ Finset.range J, (b i : ℝ)) * (B * d / (2*π) + 1) +
      (J:ℝ) * K * (n * (2 * (B * (4*η) / (2*π) + 1))) := by
  have h₁ (i : ℕ) (_ : i ∈ Finset.range J) :
      ((coarseExclusion B n b d i).card : ℝ) ≤ b i * (B * d / (2*π) + 1) := by
    rw [coarseExclusion, Finset.card_product, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.mpr (lostLabels_card _ _))
      (windowGrid_count _ _ hd.le) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h₂ (p : Fin J × Fin K) (_ : p ∈ Finset.univ) :
      ((edgeExclusion B n d e η p).card : ℝ) ≤ n * (2 * (B * (4*η) / (2*π) + 1)) := by
    rw [edgeExclusion, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
    rw [Nat.cast_add, two_mul (B * (4*η) / (2*π) + 1)]
    exact add_le_add (windowGrid_count _ _ (by positivity)) (windowGrid_count _ _ (by positivity))
  have h₃ := biUnion_count (Finset.range J) _ _ h₁
  have h₄ := biUnion_count Finset.univ _ _ h₂
  rw [← Finset.sum_mul] at h₃
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at h₄
  have hu := (Finset.card_le_card (patch_complement_subset (B := B) (n := n) (b := b)
    (η := η) hd he hde hj)).trans (Finset.card_union_le _ _)
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_add]
  exact add_le_add h₃ h₄

end Schinzel.Grid
