module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-!
# Order of a polynomial determinant at a point

Write each column as its value at the point plus a multiple of X - x.
In a nonzero term of the multilinear expansion the constant columns
are linearly independent, so there are at most as many as the rank of
the specialized matrix.
-/

namespace Schinzel
open Matrix Polynomial

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private theorem constant_column_bound (A : Matrix ι ι K) (s : Finset ι)
    (v : ι → ι → K[X])
    (hli : LinearIndependent K[X] (s.piecewise v (fun j i => C (A i j)))) :
    sᶜ.card ≤ A.rank := by
  let e : (ι → K) →ₗ[K] (ι → K[X]) := (Algebra.linearMap K K[X]).compLeft ι
  have h : LinearIndependent K (A.col ∘ (Subtype.val : ↥(sᶜ) → ι)) := by
    apply LinearIndependent.of_comp e
    have hli' := (hli.restrict_scalars' K).comp (Subtype.val : ↥(sᶜ) → ι)
      Subtype.val_injective
    convert hli' using 1
    funext j
    simp only [Function.comp_apply]
    rw [Finset.piecewise_eq_of_notMem _ _ _
      (Finset.mem_compl.mp j.property)]
    rfl
  rw [Matrix.rank_eq_finrank_span_cols, ← Fintype.card_coe,
    linearIndependent_iff_card_eq_finrank_span.mp h]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

/-- The corank at x is a lower bound for the order of vanishing there.
The divisibility statement also applies when the determinant is zero. -/
theorem det_dvd_of_specialized_rank (M : Matrix ι ι K[X]) (x : K) {k : ℕ}
    (h : ((evalRingHom x).mapMatrix M).rank + k ≤ Fintype.card ι) :
    (X - C x)^k ∣ M.det := by
  let p := X - C x
  let A := (evalRingHom x).mapMatrix M
  let u := fun j i => C (A i j)
  have hd (j i : ι) : p ∣ M i j - u j i := X_sub_C_dvd_sub_C_eval
  choose w hw using hd
  have he : M.col = (fun j => p • w j) + u := by
    funext j i
    exact (sub_eq_iff_eq_add.mp (hw j i))
  rw [← M.det_transpose]
  change p^k ∣ detRowAlternating M.col
  rw [he, AlternatingMap.map_add_univ]
  apply Finset.dvd_sum
  intro s _
  by_cases hk : k ≤ s.card
  · have hs : s.piecewise (fun j => p • w j) u =
        fun j => (if j ∈ s then p else 1) • (s.piecewise w u j) := by
      funext j
      by_cases hj : j ∈ s <;> simp [hj]
    rw [hs, AlternatingMap.map_smul_univ, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const, smul_eq_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p hk) _
  · have hz : detRowAlternating (s.piecewise (fun j => p • w j) u) = 0 := by
      apply AlternatingMap.map_linearDependent
      intro hli
      have hc := constant_column_bound A s _ hli
      rw [Finset.card_compl] at hc
      change A.rank + k ≤ _ at h
      omega
    rw [hz]
    exact dvd_zero _

end Schinzel
