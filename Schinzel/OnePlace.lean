module

public import Schinzel.DiscriminantHeight

@[expose] public section

/-!
# One infinite place for all the covers

A local determinant is bounded above by Hadamard's inequality. Its
deficit from d log N is nonnegative. Summing the deficits with local
multiplicities bounds each individual deficit, so a single place
works simultaneously for all the matrices. For descent we work
throughout with the square of the determinant.
-/

noncomputable section
namespace Schinzel
open Polynomial Matrix NumberField Real

variable {K : Type*} [Field K] [NumberField K] {d N : ℕ}

/-- The coefficient sum at an infinite place. -/
def archSum (P : K[X]) (w : InfinitePlace K) : ℝ := ∑ i ∈ P.support, w (P.coeff i)

omit [NumberField K] in
theorem archSum_pos {P : K[X]} (hp : P ≠ 0) (w : InfinitePlace K) :
    0 < archSum P w :=
  Finset.sum_pos (fun _ hi => w.val.pos (mem_support_iff.mp hi)) (support_nonempty.mpr hp)

theorem one_place_deficit (f : InfinitePlace K → ℝ) (B A : ℝ) (hb : ∀ w, f w ≤ B)
    (ha : (Module.finrank ℚ K : ℝ) * A ≤ ∑ w, (w.mult : ℝ) * f w)
    (w : InfinitePlace K) :
    B - (Module.finrank ℚ K : ℝ) * (B - A) ≤ f w := by
  have hp : 1 ≤ (w.mult : ℝ) := by exact_mod_cast (InfinitePlace.mult_pos (w := w))
  have h : B - f w ≤ ∑ u : InfinitePlace K, (u.mult : ℝ) * (B - f u) :=
    (le_mul_of_one_le_left (sub_nonneg.mpr (hb w)) hp).trans
      (Finset.single_le_sum (f := fun u : InfinitePlace K => (u.mult : ℝ) * (B - f u))
        (fun u _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hb u))) (Finset.mem_univ w))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at h
  linarith only [ha, h]

/-- The product formula for a nonzero scalar Δ, usually the descended
square of the evaluation determinant. Multiplicative inequalities at
the finite places suffice. -/
theorem one_place_mean {Δ : K} (hΔ : Δ ≠ 0) {P H : K[X]} (hp : P ≠ 0) (hh : H ≠ 0)
    (hfin : ∀ v : FinitePlace K, v Δ / (gauss v P ^ d) ^ 2 ≤
      v H.discr / gauss v H ^ (2 * (H.natDegree - 1))) :
    (Module.finrank ℚ K : ℝ) * (discriminantHeight H - 2*d*coefficientHeight P) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w Δ / (archSum P w ^ d) ^ 2) := by
  classical
  have h₁ := gauss_log_support hp
  have h₂ := discr_log_support hh (2 * (H.natDegree - 1))
  have h₃ := FinitePlace.hasFiniteMulSupport hΔ
  let S := h₁.toFinset ∪ (h₂.toFinset ∪ h₃.toFinset)
  have hs₁ : h₁.toFinset ⊆ S := Finset.subset_union_left
  have hs₂ : h₂.toFinset ⊆ S := Finset.subset_union_left.trans Finset.subset_union_right
  have hs₃ : h₃.toFinset ⊆ S := Finset.subset_union_right.trans Finset.subset_union_right
  have hlocal (v : FinitePlace K) (_ : v ∈ S) :
      log (v Δ) - 2*d*log (gauss v P) ≤ log (v H.discr / gauss v H ^ (2 * (H.natDegree - 1))) := by
    have hv : 0 < v Δ := v.val.pos hΔ
    have hg := pow_pos (pow_pos (gauss_pos v hp) d) 2
    have h := log_le_log (div_pos hv hg) (hfin v)
    rw [log_div hv.ne' hg.ne', log_pow, log_pow, Nat.cast_ofNat, ← mul_assoc] at h
    exact h
  have hsum := Finset.sum_le_sum hlocal
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hinf (w : InfinitePlace K) :
      w.mult * log (w Δ / (archSum P w ^ d) ^ 2) =
        (w.mult : ℝ) * log (w Δ) - 2*d*((w.mult : ℝ) * log (archSum P w)) := by
    rw [log_div (show w Δ ≠ 0 from (w.val.pos hΔ).ne')
      (pow_pos (pow_pos (archSum_pos hp w) _) _).ne', log_pow, log_pow]
    ring
  have hN := (Nat.cast_pos.mpr Module.finrank_pos : 0 < (Module.finrank ℚ K : ℝ)).ne'
  simp_rw [hinf]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, discriminantHeight, coefficientHeight,
    finsum_eq_sum_of_support_toFinset_subset _ h₁ hs₁,
    finsum_eq_sum_of_support_toFinset_subset _ h₂ hs₂,
    ← mul_div_assoc, ← sub_div, mul_div_cancel₀ _ hN]
  unfold archSum
  linarith only [hsum, determinant_product_formula hΔ S hs₃]

/-- The loss is multiplied by the degree of K, independently of any
field extension used to evaluate the determinant. -/
theorem one_place_bound {Δ : K} (hΔ : Δ ≠ 0) {P H : K[X]} (hp : P ≠ 0) (hh : H ≠ 0)
    (hfin : ∀ v : FinitePlace K, v Δ / (gauss v P ^ d) ^ 2 ≤
      v H.discr / gauss v H ^ (2 * (H.natDegree - 1)))
    (harch : ∀ w : InfinitePlace K, log (w Δ / (archSum P w ^ d) ^ 2) ≤ d * log d)
    (hd : 0 < d) (hN : d ≤ N) (w : InfinitePlace K) :
    d * log N - (Module.finrank ℚ K : ℝ) *
      (d * log N - discriminantHeight H + 2*d*coefficientHeight P) ≤
        log (w Δ / (archSum P w ^ d) ^ 2) := by
  have hle := mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr hN)) (Nat.cast_nonneg (α := ℝ) d)
  rw [show d * log N - discriminantHeight H + 2*d*coefficientHeight P =
      d * log N - (discriminantHeight H - 2*d*coefficientHeight P) by ring]
  exact one_place_deficit _ _ _ (fun u => (harch u).trans hle)
    (one_place_mean hΔ hp hh hfin) w

end Schinzel
