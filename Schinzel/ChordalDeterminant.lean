module

public import Schinzel.FiniteDeterminant
public import Schinzel.ChordalProduct
public import Schinzel.ChartPartition

@[expose] public section

/-!
# The chordal determinant inequality

The product over ordered pairs avoids choosing an order on the roots.
A simultaneous reindexing of rows and columns leaves the determinant
unchanged. The ordering used in the proof may vary with the place.
-/

namespace Schinzel
open Polynomial Matrix
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The finite-place determinant estimate of §4.1. The scalar c may be
any nonzero coefficient attaining the common local bound. -/
theorem chordal_det_bound (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (z : ι → K) (M : Matrix ι ι K) (c : K) (hc : c ≠ 0)
    (hl : ∀ i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ v c) ∧ ∀ j, f.eval (z j) = M i j)
    (hr : ∀ i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ v c) ∧ ∀ j, f.eval ((z j)⁻¹) = M i j) :
    (v M.det / v c ^ Fintype.card ι) ^ 2 ≤ chordalProduct v z := by
  obtain ⟨m, n, e, he, he'⟩ := chart_partition (fun j => v (z j) ≤ 1)
  let x := fun i => z (e (.inl i))
  let y := fun i => z (e (.inr i))
  have hy : ∀ i, 1 < v (y i) := fun i => lt_of_not_ge (he' i)
  have hz : z ∘ e = Sum.elim x y := by funext i; cases i <;> rfl
  have hcard : Fintype.card ι = m + n := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hb := finite_det_blocks v hv x y he hy (M.submatrix e e) c hc (by
    intro i
    obtain ⟨f, hf, h⟩ := hl (e i)
    exact ⟨f, hf, fun j => h (e (.inl j))⟩) (by
    intro i
    obtain ⟨f, hf, h⟩ := hr (e i)
    exact ⟨f, hf, fun j => h (e (.inr j))⟩)
  rw [det_submatrix_equiv_self] at hb
  rw [hcard, ← chordalProduct_comp v z e, hz, chordalProduct_split v hv x y he hy, ← mul_pow]
  exact pow_le_pow_left₀ (div_nonneg (v.nonneg _) (pow_nonneg (v.nonneg _) _)) hb _

end Schinzel
