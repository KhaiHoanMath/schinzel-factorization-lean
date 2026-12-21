module

public import Schinzel.DeterminantProduct
public import Schinzel.RootDiscriminant
public import Schinzel.InfiniteDeterminant

@[expose] public section

/-!
# Discriminant comparison for a square evaluation matrix

Work over a number field containing the roots. The product formula
applies directly to the determinant in this field. In particular there
is no choice of extension of a place in the inequalities below.
-/

namespace Schinzel
open NumberField Polynomial Matrix Real

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

/-- The discriminant lower bound for the determinant in §4.1, in the
splitting field and before division by its absolute degree. Take S to
contain all places contributing to the finite sums and the determinant. -/
theorem discriminant_comparison [Nonempty ι] (z : ι → K) (M : Matrix ι ι K) (hd : M.det ≠ 0)
    (H : K[X]) (a : K) (han : a ≠ 0) (he : H = C a * ∏ i, (X - C (z i)))
    (S : Finset (FinitePlace K)) (hs : (FinitePlace.hasFiniteMulSupport hd).toFinset ⊆ S)
    (c : FinitePlace K → K) (hc : ∀ v ∈ S, c v ≠ 0)
    (A : InfinitePlace K → ℝ) (ha : ∀ w, 0 < A w)
    (hl : ∀ v ∈ S, ∀ i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ v (c v)) ∧
      ∀ j, f.eval (z j) = M i j)
    (hr : ∀ v ∈ S, ∀ i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ v (c v)) ∧
      ∀ j, f.eval ((z j)⁻¹) = M i j) :
    -(∑ v ∈ S, log (v H.discr / H.gaussNorm v.val 1 ^ (2 * (H.natDegree - 1)))) -
      2 * (Fintype.card ι : ℝ) *
        ((∑ v ∈ S, log (v (c v))) + ∑ w, (w.mult : ℝ) * log (A w)) ≤
      2 * ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w M.det / A w ^ Fintype.card ι) := by
  have hb := determinant_comparison z M hd S hs c hc A ha hl hr
  have hloc (v : FinitePlace K) : chordalProduct v.val z =
      v H.discr / H.gaussNorm v.val 1 ^ (2 * (H.natDegree - 1)) :=
    chordalProduct_discr v.val (FinitePlace.add_le v) z H a han he
  simp_rw [hloc] at hb
  exact hb

/-- The complementary upper bound for the same quantity at infinity. -/
theorem archimedean_comparison [Nonempty ι] (M : Matrix ι ι K) (hd : M.det ≠ 0)
    (A : InfinitePlace K → ℝ) (ha : ∀ w, 0 < A w)
    (hb : ∀ (w : InfinitePlace K) i j, w (M i j) ≤ A w) :
    2 * (∑ w : InfinitePlace K, (w.mult : ℝ) * log (w M.det / A w ^ Fintype.card ι)) ≤
      (Module.finrank ℚ K : ℝ) * ((Fintype.card ι : ℝ) * log (Fintype.card ι)) := by
  have h (w : InfinitePlace K) :
      2 * log (w M.det / A w ^ Fintype.card ι) ≤
        (Fintype.card ι : ℝ) * log (Fintype.card ι) := by
    have hne : (w.embedding.mapMatrix M).det ≠ 0 := by
      rw [← RingHom.map_det]
      exact (map_ne_zero w.embedding).mpr hd
    have hs (i j) : ‖w.embedding.mapMatrix M i j‖ ≤ A w := by
      change ‖w.embedding (M i j)‖ ≤ A w
      rw [InfinitePlace.norm_embedding_eq]
      exact hb w i j
    have h' := infinite_det_log_bound _ (ha w) hs Fintype.card_pos hne
    rw [← RingHom.map_det, InfinitePlace.norm_embedding_eq] at h'
    exact h'
  rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h w) (Nat.cast_nonneg _)

/-- Combining the two comparisons gives the upper bound in §4.1 for
any admissible nonsingular system of evaluation rows. -/
theorem discriminant_upper [Nonempty ι] (z : ι → K) (M : Matrix ι ι K) (hd : M.det ≠ 0)
    (H : K[X]) (a : K) (han : a ≠ 0) (he : H = C a * ∏ i, (X - C (z i)))
    (S : Finset (FinitePlace K)) (hs : (FinitePlace.hasFiniteMulSupport hd).toFinset ⊆ S)
    (c : FinitePlace K → K) (hc : ∀ v ∈ S, c v ≠ 0)
    (A : InfinitePlace K → ℝ) (ha : ∀ w, 0 < A w)
    (hb : ∀ (w : InfinitePlace K) i j, w (M i j) ≤ A w)
    (hl : ∀ v ∈ S, ∀ i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ v (c v)) ∧
      ∀ j, f.eval (z j) = M i j)
    (hr : ∀ v ∈ S, ∀ i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ v (c v)) ∧
      ∀ j, f.eval ((z j)⁻¹) = M i j) :
    -(∑ v ∈ S, log (v H.discr / H.gaussNorm v.val 1 ^ (2 * (H.natDegree - 1)))) -
      2 * (Fintype.card ι : ℝ) *
        ((∑ v ∈ S, log (v (c v))) + ∑ w, (w.mult : ℝ) * log (A w)) ≤
      (Module.finrank ℚ K : ℝ) * ((Fintype.card ι : ℝ) * log (Fintype.card ι)) :=
  (discriminant_comparison z M hd H a han he S hs c hc A ha hl hr).trans
    (archimedean_comparison M hd A ha hb)

end Schinzel
