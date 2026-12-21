module

public import Schinzel.EvaluationDescent
public import Schinzel.EvaluationVandermonde
public import Schinzel.DiscriminantMap

@[expose] public section

/-!
# Descent of the squared evaluation determinant

Write the matrix as a coefficient matrix over K times the transposed
Vandermonde matrix of the roots. Squaring expresses the result in K
and removes the dependence on the ordering of the roots. The identity
works for every embedding of K, so the product formula can be applied
directly in the fixed field K.
-/

namespace Schinzel
open Polynomial Matrix

variable {K L : Type*} [Field K] [Field L] {d : ℕ}

/-- The ground-field scalar for the evaluation determinant. Here a is
the leading coefficient of H, which need not be one. -/
noncomputable def evaluationSquare (H : K[X]) (a : K) (f : Fin d → K[X]) : K :=
  (Matrix.of fun i (k : Fin d) => (f i % H).coeff k).det ^ 2 *
    (H.discr / a ^ (2 * (d - 1)))

theorem evaluationSquare_map [NeZero d] (φ : K →+* L) (H : K[X]) (a : K) (ha : a ≠ 0)
    (z : Fin d → L) (he : H.map φ = C (φ a) * ∏ i, (X - C (z i))) (f : Fin d → K[X]) :
    φ (evaluationSquare H a f) =
      (Matrix.of fun i j => (f i).eval₂ φ (z j)).det ^ 2 := by
  have ha' := (map_ne_zero φ).mpr ha
  have hd : H.natDegree = d := by
    rw [← natDegree_map_eq_of_injective φ.injective H, he, natDegree_C_mul ha',
      root_product_degree, Fintype.card_fin]
  have hr (j : Fin d) : H.eval₂ φ (z j) = 0 := by
    rw [eval₂_eq_eval_map, he, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [eval_sub, eval_X, eval_C, sub_self]), mul_zero]
  let B := Matrix.of fun i (k : Fin d) => (f i % H).coeff k
  have hmat : (Matrix.of fun i j => (f i).eval₂ φ (z j)) =
      φ.mapMatrix B * (vandermonde z)ᵀ := by
    ext i j
    rw [Matrix.of_apply, evaluation_remainder φ H hd z hr, Matrix.mul_apply]
    rfl
  have hv : φ (H.discr / a ^ (2 * (d - 1))) = (vandermonde z).det ^ 2 := by
    have hpos : 0 < (∏ i, (X - C (z i))).natDegree := by
      rw [root_product_degree, Fintype.card_fin]
      exact NeZero.pos d
    rw [map_div₀, map_pow, ← discr_map_field, he, discr_C_mul _ hpos _ ha',
      discr_monic_vandermonde, root_product_degree, Fintype.card_fin,
      mul_div_cancel_left₀ _ (pow_ne_zero _ ha')]
  rw [hmat, det_mul, det_transpose, mul_pow, ← RingHom.map_det, evaluationSquare,
    _root_.map_mul, _root_.map_pow, hv]

/-- Squaring the evaluation determinant gives an element of the ground
field without a Galois hypothesis on L. -/
theorem det_square_descent [Algebra K L] [NeZero d] (H : K[X]) (a : K) (ha : a ≠ 0)
    (z : Fin d → L) (he : H.map (algebraMap K L) = C (algebraMap K L a) * ∏ i, (X - C (z i)))
    (f : Fin d → K[X]) :
    ∃ Δ : K, algebraMap K L Δ = (Matrix.of fun i j =>
      (f i).eval₂ (algebraMap K L) (z j)).det ^ 2 :=
  ⟨evaluationSquare H a f, evaluationSquare_map _ H a ha z he f⟩

end Schinzel
