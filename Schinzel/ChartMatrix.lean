module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Two blocks of polynomial evaluations

The rows use a separate interpolation polynomial on each block. Factoring
out the two transposed evaluation matrices gives divisibility over the
coefficient ring, including when some of the nodes coincide.
-/

namespace Schinzel
open Matrix

/-- The determinant contains both Vandermonde factors. -/
theorem chart_vandermonde_dvd {R : Type*} [CommRing R] {m n : ℕ}
    (x : Fin m → R) (y : Fin n → R)
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R)
    (hl : ∀ i, ∃ c : Fin m → R, ∀ j : Fin m,
      (∑ k : Fin m, c k * x j ^ (k : ℕ)) = M i (.inl j))
    (hr : ∀ i, ∃ c : Fin n → R, ∀ j : Fin n,
      (∑ k : Fin n, c k * y j ^ (k : ℕ)) = M i (.inr j)) :
    (vandermonde x).det * (vandermonde y).det ∣ M.det := by
  choose f hf using hl
  choose g hg using hr
  let A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R :=
    fun i => Sum.elim (f i) (g i)
  have he : M = A * fromBlocks (vandermonde x)ᵀ 0 0 (vandermonde y)ᵀ := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    cases j with
    | inl j =>
      simpa [A, vandermonde_apply] using (hf i j).symm
    | inr j =>
      simpa [A, vandermonde_apply] using (hg i j).symm
  rw [he, det_mul, det_fromBlocks_zero₂₁, det_transpose, det_transpose]
  exact dvd_mul_left _ _

end Schinzel
