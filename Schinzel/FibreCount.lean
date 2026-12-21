module

public import Mathlib.RingTheory.Polynomial.Content

@[expose] public section

/-!
# Counting branches at an exceptional fibre

The finite roots contribute with multiplicity. A multiple root of
multiplicity e costs at most twice its contribution e − 1 to the
degree of the gcd with the derivative. A simple zero costs one more.
The difference between generic and specialized degree counts the
roots at infinity of the homogenized polynomial.
-/

noncomputable section
namespace Schinzel
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] {f : K[X]}

/-- Sum of multiplicities over any finite set of distinct points. -/
theorem sum_multiplicities_le (p : K[X]) (s : Finset K) :
    (∑ y ∈ s, p.rootMultiplicity y) ≤ p.natDegree := by
  have h : (∑ y ∈ s ∪ p.roots.toFinset, p.rootMultiplicity y) = p.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq, ← Finset.sum_subset Finset.subset_union_right]
    · simp only [count_roots]
    · intro y _ hy
      rw [← count_roots]
      exact Multiset.count_eq_zero.mpr (fun h => hy (Multiset.mem_toFinset.mpr h))
  exact (Finset.sum_le_sum_of_subset (Finset.subset_union_left (s₁ := s))).trans
    (h.trans_le (card_roots' p))

theorem root_multiplicity_gcd (hf : f ≠ 0) (y : K) :
    f.rootMultiplicity y - 1 ≤ (gcd f f.derivative).rootMultiplicity y := by
  apply (le_rootMultiplicity_iff (gcd_ne_zero_of_left hf)).mpr
  exact dvd_gcd ((pow_dvd_pow _ (Nat.sub_le ..)).trans (f.pow_rootMultiplicity_dvd y))
    (pow_sub_one_dvd_derivative_of_pow_dvd (f.pow_rootMultiplicity_dvd y))

/-- Count all branches at infinity and all finite branches meeting a
multiple root or zero. Zero is counted only once when it is multiple. -/
def fibreLoss (n : ℕ) (f : K[X]) : ℕ :=
  n - f.natDegree +
    ∑ y ∈ f.roots.toFinset, if y = 0 ∨ 1 < f.rootMultiplicity y then f.rootMultiplicity y else 0

theorem fibreLoss_le (n : ℕ) (hf : f ≠ 0) :
    fibreLoss n f ≤ n - f.natDegree + 2 * (gcd f f.derivative).natDegree +
      (if f.eval 0 = 0 then 1 else 0) := by
  let m := if f.eval 0 = 0 then 1 else 0
  have hloc (y : K) (hy : y ∈ f.roots.toFinset) :
      (if y = 0 ∨ 1 < f.rootMultiplicity y then f.rootMultiplicity y else 0) ≤
        2 * (gcd f f.derivative).rootMultiplicity y + (if y = 0 then m else 0) := by
    have h := root_multiplicity_gcd hf y
    by_cases hz : y = 0
    · subst y
      have he : f.eval 0 = 0 := (mem_roots hf).mp (Multiset.mem_toFinset.mp hy)
      simp only [m, he, true_or, ite_true]
      omega
    · simp only [hz, false_or, ite_false, add_zero]
      split <;> omega
  have hcount := Finset.sum_le_sum hloc
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq'] at hcount
  have ht := sum_multiplicities_le (gcd f f.derivative) f.roots.toFinset
  have hm : (if 0 ∈ f.roots.toFinset then m else 0) ≤ m := by split <;> omega
  change fibreLoss n f ≤ n - f.natDegree + 2 * (gcd f f.derivative).natDegree + m
  unfold fibreLoss
  omega

end Schinzel
