module

public import Schinzel.FibreCount
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-!
# Simple nonzero roots account for all uncharged branches

At a singular fibre we can start one local nonvanishing branch at
each simple nonzero root. The degree deficit of this initial family
is exactly the charge used in the resultant estimate.
-/

namespace Schinzel
open Polynomial
open scoped Classical

theorem fibreLoss_add_simple_card {K : Type*} [Field K] [IsAlgClosed K]
    {f : K[X]} {n : ℕ} (hf : f ≠ 0) (hd : f.natDegree ≤ n) :
    fibreLoss n f + (f.roots.toFinset.filter fun y => y ≠ 0 ∧ f.derivative.eval y ≠ 0).card = n := by
  have hsum : (∑ y ∈ f.roots.toFinset, f.rootMultiplicity y) = f.natDegree := by
    rw [(IsAlgClosed.splits f).natDegree_eq_card_roots, ← Multiset.toFinset_sum_count_eq]
    simp only [count_roots]
  rw [fibreLoss, Finset.card_filter, add_assoc, ← Finset.sum_add_distrib]
  refine Eq.trans ?_ (Nat.sub_add_cancel hd)
  apply congrArg (n - f.natDegree + ·)
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun y hy => ?_
  have hroot := (mem_roots hf).mp (Multiset.mem_toFinset.mp hy)
  have hm := (rootMultiplicity_pos hf).mpr hroot
  have h : 1 < f.rootMultiplicity y ↔ f.derivative.eval y = 0 :=
    (one_lt_rootMultiplicity_iff_isRoot hf).trans (and_iff_right hroot)
  by_cases hz : y = 0
  · simp [hz]
  by_cases he : f.derivative.eval y = 0
  · simp [he, h.mpr he]
  have : f.rootMultiplicity y = 1 := le_antisymm (le_of_not_gt (mt h.mp he)) hm
  simp [hz, he, this]

end Schinzel
