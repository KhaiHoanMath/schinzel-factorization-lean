module

public import Schinzel.OnePlace
public import Schinzel.CoverRootHeight

@[expose] public section

/-!
# Uniform bound for a truncation on a fibre

Inside the unit disc use the upper coefficients directly. Outside the
disc the complementary expression has zero constant term. Removing
this factor of the reciprocal variable pays for the extra factor |y|.
The estimate also covers a fibre of smaller degree.
-/

namespace Schinzel
open Polynomial NumberField

variable {K : Type*} [Field K]

/-- The two expressions for a cut on opposite sides of the unit circle.
The argument includes the root zero, which only needs the first chart. -/
theorem upperCut_abs_scale (v : AbsoluteValue K ℝ) {P : K[X]} {y : K}
    (hy : P.eval y = 0) (k : ℕ) :
    v ((upperCut P k).eval y) * max 1 (v y) ≤ ∑ i ∈ P.support, v (P.coeff i) := by
  by_cases h : v y ≤ 1
  · rw [max_eq_left h, mul_one]
    exact row_eval_bound v P _ y h (fun i => i+k)
      (fun _ _ _ _ he => Nat.add_right_cancel he) (fun i _ => by rw [upperCut_coeff])
  have hlarge := lt_of_not_ge h
  have hn : y ≠ 0 := v.pos_iff.mp (zero_lt_one.trans hlarge)
  have hrec : v y⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hlarge.le
  have hzero : (lowerCut P k).coeff 0 = 0 := by simp [lowerCut_coeff]
  have he := congrArg (eval y⁻¹) (divX_mul_X_add (lowerCut P k))
  rw [eval_add, eval_mul, eval_X, eval_C, hzero, add_zero] at he
  rw [max_eq_right hlarge.le, ← _root_.map_mul, ← truncation_at_root hn hy k,
    ← he, inv_mul_cancel_right₀ hn]
  have hs (i : ℕ) (hi : i ∈ (divX (lowerCut P k)).support) : 0 < i+1 ∧ i+1 ≤ k := by
    refine lowerCut_support P k ?_
    rwa [mem_support_iff, ← coeff_divX, ← mem_support_iff]
  apply row_eval_bound v P _ _ hrec (fun i => k-(i+1))
  · intro i hi j hj heq
    have hi' := (hs i hi).2
    have hj' := (hs j hj).2
    change k-(i+1) = k-(j+1) at heq
    omega
  · intro i hi
    rw [coeff_divX, lowerCut_coeff, ite_eq_left (hs i hi), v.map_neg]

variable {G : Polynomial (K[X])} {B L : ℕ}

/-- The absolute coefficient sum of the specialized fibre at x. -/
theorem fibre_coeff_norm (v : InfinitePlace K) (hB : L < B)
    (hG : ∀ i, (G.coeff i).natDegree ≤ L) (x : ℂ) :
    (∑ i ∈ (G.map (eval₂RingHom v.embedding x)).support,
      ‖(G.map (eval₂RingHom v.embedding x)).coeff i‖) ≤
        archSum (planeSpecialize B G) v * (max 1 ‖x‖)^L := by
  let w := InfinitePlace.mk (RingHom.id ℂ)
  have he (a : K) : w (v.embedding a) = v a := InfinitePlace.norm_embedding_eq v a
  rw [archSum, planeSpecialize_coeff_sum hB hG v, Finset.sum_mul]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _)
    (fun _ _ _ => norm_nonneg _)).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [coeff_map]
  have hd : ((G.coeff i).map v.embedding).natDegree ≤ L := by
    rw [natDegree_map_eq_of_injective v.embedding.injective]
    exact hG i
  have h := infinitePlace_eval_bound w x hd
  rw [eval_map, support_map_of_injective _ v.embedding.injective] at h
  simp_rw [coeff_map, he] at h
  exact h

/-- Bound on any fibre, without a restriction on either modulus. -/
theorem fibre_cut_norm (v : InfinitePlace K) (hB : L < B)
    (hG : ∀ i, (G.coeff i).natDegree ≤ L) (x y : ℂ)
    (hy : G.eval₂ (eval₂RingHom v.embedding x) y = 0) (k : ℕ) :
    ‖(upperCut G k).eval₂ (eval₂RingHom v.embedding x) y‖ * max 1 ‖y‖ ≤
      archSum (planeSpecialize B G) v * (max 1 ‖x‖)^L := by
  have hm : (upperCut G k).map (eval₂RingHom v.embedding x) =
      upperCut (G.map (eval₂RingHom v.embedding x)) k := by
    ext i
    rw [coeff_map, upperCut_coeff, upperCut_coeff, coeff_map]
  rw [eval₂_eq_eval_map] at hy
  rw [eval₂_eq_eval_map, hm]
  exact (upperCut_abs_scale (InfinitePlace.mk (RingHom.id ℂ)).val hy k).trans
    (fibre_coeff_norm v hB hG x)

end Schinzel
