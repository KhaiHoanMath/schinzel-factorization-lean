module

public import Schinzel.ChartEvaluation
public import Schinzel.ChartMatrix
public import Schinzel.ChartIntegral
public import Schinzel.Chordal

@[expose] public section

/-!
# Evaluation determinants at a finite place

The first block uses the roots in the closed unit ball. The second
uses the inverses of the other roots. Reduce the two polynomial
expressions separately over the valuation ring. The resulting
factorization of matrices extracts the two Vandermonde products
without any assumption about the reduction of the roots.
-/

namespace Schinzel
open Polynomial Matrix

variable {K : Type*} [Field K] {m n : ℕ}

private theorem ball_vandermonde (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (x : Fin m → finiteBall v hv) :
    v ((finiteBall v hv).subtype (vandermonde x).det) =
      ∏ i, ∏ j ∈ Finset.Ioi i, v ((x j : K) - (x i : K)) := by
  simp only [det_vandermonde, map_prod, map_sub, Subring.subtype_apply]

theorem finite_det_blocks (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (x : Fin m → K) (y : Fin n → K) (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, 1 < v (y i))
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) (c : K) (hc : c ≠ 0)
    (hl : ∀ i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ v c) ∧ ∀ j, f.eval (x j) = M i (.inl j))
    (hr : ∀ i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ v c) ∧ ∀ j, f.eval ((y j)⁻¹) = M i (.inr j)) :
    v M.det / v c ^ (m+n) ≤
      (∏ i, ∏ j ∈ Finset.Ioi i, chordal v (x i) (x j)) *
      (∏ i, ∏ j ∈ Finset.Ioi i, chordal v (y i) (y j)) := by
  let R := finiteBall v hv
  let a : Fin m → R := fun i => ⟨x i, hx i⟩
  let b : Fin n → R := fun i => ⟨(y i)⁻¹, by
    change v (y i)⁻¹ ≤ 1
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (hy i).le⟩
  choose p hp hp' using hl
  choose q hq hq' using hr
  choose f hf using fun i => scaled_integral_row v hv c hc (p i) (hp i)
  choose g hg using fun i => scaled_integral_row v hv c hc (q i) (hq i)
  let N : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R :=
    fun i => Sum.elim (fun j => (f i).eval (a j)) (fun j => (g i).eval (b j))
  have hmap : R.subtype.mapMatrix N = c⁻¹ • M := by
    ext i j
    cases j with
    | inl j =>
      change (↑((f i).eval (a j)) : K) = c⁻¹ * M i (.inl j)
      rw [hf i, show (a j : K) = x j from rfl, hp']
    | inr j =>
      change (↑((g i).eval (b j)) : K) = c⁻¹ * M i (.inr j)
      rw [hg i, show (b j : K) = (y j)⁻¹ from rfl, hq']
  obtain ⟨z, hz⟩ := chart_vandermonde_dvd a b N
    (fun i => evaluation_row a (f i)) (fun i => evaluation_row b (g i))
  have hval : v (R.subtype N.det) = v M.det / v c ^ (m+n) := by
    rw [RingHom.map_det, hmap, det_smul, map_mul, map_pow, map_inv₀, inv_pow,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, div_eq_inv_mul]
  rw [← hval, hz, map_mul, map_mul]
  apply (mul_le_of_le_one_right (v.nonneg _) (show v (R.subtype z) ≤ 1 from z.property)).trans_eq
  rw [map_mul, map_mul, ball_vandermonde, ball_vandermonde]
  simp only [chordal_small v (hx _) (hx _), chordal_large v (hy _) (hy _), a, b]

end Schinzel
