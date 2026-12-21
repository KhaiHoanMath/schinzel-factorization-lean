module

public import Schinzel.OnePlaceLocal
public import Schinzel.EvaluationDeterminant

@[expose] public section

/-!
# Evaluation over a splitting field

The roots of the divisor may lie in any algebraic extension. At each
finite place, the direct and reciprocal polynomial representatives can
be chosen anew. Descent only needs one system of direct representatives.
-/

noncomputable section
namespace Schinzel
open Polynomial Matrix NumberField Real

variable {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L] {d N : ℕ} [NeZero d]

private theorem finite_place_exists (K : Type*) [Field K] [NumberField K] :
    Nonempty (FinitePlace K) := by
  by_contra hn
  have : IsEmpty (FinitePlace K) := not_nonempty_iff.mp hn
  have hx : (↑(2 : ℕ) : K) ≠ 0 := by norm_num
  have hs := determinant_product_formula hx ∅ (fun {v} _ => isEmptyElim v)
  simp only [Finset.sum_empty, add_zero, InfinitePlace.map_natCast, ← Finset.sum_mul,
    ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at hs
  exact (mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (log_pos (by norm_num))).ne' hs

theorem one_place_extend_finite (L : Type*) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (v : FinitePlace K) :
    ∃ t : AbsoluteValue L ℝ, IsNonarchimedean t ∧ ∀ x : K, t (algebraMap K L x) = v x := by
  obtain ⟨u, hu, hu'⟩ := exists_gauss_extension v
  let ι : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨u.comp ι.toRingHom.injective, ?_, ?_⟩
  · intro x y
    change u (ι (x + y)) ≤ max (u (ι x)) (u (ι y))
    rw [map_add]
    exact hu _ _
  · intro x
    change u (ι (algebraMap K L x)) = v x
    rw [ι.commutes, hu']

omit [NumberField K] in
theorem one_place_extend_arch (L : Type*) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (w : InfinitePlace K) :
    ∃ φ : L →+* ℂ, ∀ x : K, ‖φ (algebraMap K L x)‖ = w x := by
  let _ : Algebra K ℂ := w.embedding.toAlgebra
  let ι : L →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨ι.toRingHom, fun x => ?_⟩
  change ‖ι (algebraMap K L x)‖ = w x
  rw [ι.commutes]
  exact InfinitePlace.norm_embedding_eq w x

/-- The loss in the determinant estimate uses the degree of the original
number field, even when its divisor does not split. The place and the
complex embedding in the conclusion can be fixed before the rows. -/
theorem one_place_descent {P H : K[X]} (hp : P ≠ 0) {a : K} (ha : a ≠ 0)
    (z : Fin d → L) (he : H.map (algebraMap K L) = C (algebraMap K L a) * ∏ i, (X - C (z i)))
    (M : Matrix (Fin d) (Fin d) L) (hd : M.det ≠ 0)
    (hl : ∀ (v : FinitePlace K) i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ gauss v P) ∧
      ∀ j, f.eval₂ (algebraMap K L) (z j) = M i j)
    (hr : ∀ (v : FinitePlace K) i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ gauss v P) ∧
      ∀ j, f.eval₂ (algebraMap K L) ((z j)⁻¹) = M i j)
    (hb : ∀ (w : InfinitePlace K) (φ : L →+* ℂ), (∀ x, ‖φ (algebraMap K L x)‖ = w x) →
      ∀ i j, ‖φ (M i j)‖ ≤ archSum P w)
    (hN : d ≤ N) (w : InfinitePlace K) (φ : L →+* ℂ)
    (hext : ∀ x, ‖φ (algebraMap K L x)‖ = w x) :
    d * log N - (Module.finrank ℚ K : ℝ) *
      (d * log N - discriminantHeight H + 2*d*coefficientHeight P) ≤
        2 * log (‖φ M.det‖ / archSum P w ^ d) := by
  obtain ⟨v⟩ := finite_place_exists K
  choose f _ hf using hl v
  obtain ⟨Δ, hΔ⟩ := det_square_descent H a ha z he f
  have heval : (Matrix.of fun i j => (f i).eval₂ (algebraMap K L) (z j)) = M :=
    Matrix.ext fun i j => hf i j
  rw [heval] at hΔ
  have hn : Δ ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mp
    (hΔ.symm ▸ pow_ne_zero 2 hd)
  have hh : H ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at he
    exact mul_ne_zero (C_ne_zero.mpr ((_root_.map_ne_zero (algebraMap K L)).mpr ha))
      (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero (z i)) he.symm
  rw [← one_place_arch_log M hΔ w φ hext]
  refine one_place_bound hn hp hh (fun u => ?_) (fun u => ?_) (NeZero.pos d) hN w
  · obtain ⟨t, ht, htu⟩ := one_place_extend_finite L u
    exact one_place_finite hp ha z he M hΔ u t ht htu (hl u) (hr u)
  · obtain ⟨ψ, hψ⟩ := one_place_extend_arch L u
    exact one_place_arch hp M hd hΔ u ψ hψ (hb u ψ hψ)

/-- The same assertion over a field already containing all the roots. -/
theorem one_place_split {P H : K[X]} (hp : P ≠ 0) {a : K} (ha : a ≠ 0)
    (z : Fin d → K) (he : H = C a * ∏ i, (X - C (z i)))
    (M : Matrix (Fin d) (Fin d) K) (hd : M.det ≠ 0)
    (hl : ∀ (v : FinitePlace K) i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ gauss v P) ∧
      ∀ j, f.eval (z j) = M i j)
    (hr : ∀ (v : FinitePlace K) i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ gauss v P) ∧
      ∀ j, f.eval ((z j)⁻¹) = M i j)
    (hb : ∀ (u : InfinitePlace K) i j, u (M i j) ≤ archSum P u)
    (hN : d ≤ N) (w : InfinitePlace K) :
    d * log N - (Module.finrank ℚ K : ℝ) *
      (d * log N - discriminantHeight H + 2*d*coefficientHeight P) ≤
        2 * log (w M.det / archSum P w ^ d) := by
  have hid : algebraMap K K = RingHom.id K := rfl
  have hsplit : H.map (algebraMap K K) = C (algebraMap K K a) * ∏ i, (X - C (z i)) := by
    simpa only [hid, Polynomial.map_id, RingHom.id_apply] using he
  have h := one_place_descent hp ha z hsplit M hd
    (by simpa only [hid, eval₂_id] using hl)
    (by simpa only [hid, eval₂_id] using hr)
    (by
      intro u φ hext i j
      change ∀ x, ‖φ x‖ = u x at hext
      rw [hext]
      exact hb u i j)
    hN w w.embedding (fun x => InfinitePlace.norm_embedding_eq w x)
  rw [InfinitePlace.norm_embedding_eq] at h
  exact h

end Schinzel
