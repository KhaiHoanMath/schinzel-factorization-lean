module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Order.Group.Int

@[expose] public section

/-!
# Weighted support intervals for univariate polynomials

Both endpoints are integral, even when the lower bound is negative.
Tracking the lower endpoint as well as the upper one lets us discard
a common monomial before counting the nonzero roots of a determinant.
-/

namespace Schinzel
open Polynomial
variable {K ι : Type*} [Field K] {q : ℕ} {lo hi lo' hi' : ℤ} {P Q : K[X]}

/-- Every exponent, multiplied by the weight q, lies in [lo, hi]. -/
def WeightBand (q : ℕ) (lo hi : ℤ) (P : K[X]) : Prop :=
  ∀ k ∈ P.support, lo ≤ (q : ℤ) * (k : ℤ) ∧ (q : ℤ) * (k : ℤ) ≤ hi

namespace WeightBand

theorem mono (h : WeightBand q lo hi P) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    WeightBand q lo' hi' P :=
  fun k hk => ⟨hl.trans (h k hk).1, (h k hk).2.trans hh⟩

theorem zero : WeightBand q lo hi (0 : K[X]) := by
  simp [WeightBand]

theorem X_pow (q n : ℕ) : WeightBand q (q * n : ℤ) (q * n : ℤ) (X ^ n : K[X]) := by
  simp [WeightBand, support_X_pow]

theorem C_mul_X_pow (q n : ℕ) (a : K) :
    WeightBand q (q * n : ℤ) (q * n : ℤ) (C a * X ^ n) := by
  intro k hk
  obtain rfl := Finset.mem_singleton.mp (support_C_mul_X_pow_subset n a hk)
  exact ⟨le_rfl, le_rfl⟩

theorem one : WeightBand q 0 0 (1 : K[X]) := by
  simpa using (X_pow (K := K) q 0)

theorem add (h : WeightBand q lo hi P) (h' : WeightBand q lo hi Q) :
    WeightBand q lo hi (P + Q) := by
  intro k hk
  exact (Finset.mem_union.mp (support_add hk)).elim (h k) (h' k)

theorem smul {S : Type*} [SMulZeroClass S K] (h : WeightBand q lo hi P) (a : S) :
    WeightBand q lo hi (a • P) :=
  fun k hk => h k (support_smul a P hk)

theorem mul (h : WeightBand q lo hi P) (h' : WeightBand q lo' hi' Q) :
    WeightBand q (lo + lo') (hi + hi') (P * Q) := by
  intro k hk
  rw [mem_support_iff, coeff_mul] at hk
  obtain ⟨⟨i, j⟩, hij, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  obtain ⟨hp, hq⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨h₁, h₂⟩ := h i (mem_support_iff.mpr hp)
  obtain ⟨h₃, h₄⟩ := h' j (mem_support_iff.mpr hq)
  rw [← show i + j = k from Finset.mem_antidiagonal.mp hij, Nat.cast_add, mul_add]
  exact ⟨add_le_add h₁ h₃, add_le_add h₂ h₄⟩

theorem sum {s : Finset ι} {f : ι → K[X]} (h : ∀ i ∈ s, WeightBand q lo hi (f i)) :
    WeightBand q lo hi (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {s : Finset ι} {f : ι → K[X]} {l u : ι → ℤ}
    (h : ∀ i ∈ s, WeightBand q (l i) (u i) (f i)) :
    WeightBand q (∑ i ∈ s, l i) (∑ i ∈ s, u i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end WeightBand
end Schinzel
