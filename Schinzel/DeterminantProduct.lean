module

public import Schinzel.ChordalDeterminant
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The product formula for an evaluation determinant

Use the number field containing all the entries. The sum at infinity
includes the local degrees and has not been divided by the absolute
degree. A finite set containing the support of the determinant suffices
for the inequality. It can be enlarged to include all the places of bad
reduction of the nodes and coefficients.
-/

namespace Schinzel
open NumberField Polynomial Matrix Real

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

theorem determinant_product_formula {x : K} (hx : x ≠ 0) (S : Finset (FinitePlace K))
    (hs : (FinitePlace.hasFiniteMulSupport hx).toFinset ⊆ S) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * log (w x)) + ∑ v ∈ S, log (v x) = 0 := by
  have h := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_toFinset_subset _ _ hs] at h
  have ha (w : InfinitePlace K) (_ : w ∈ Finset.univ) : (w x) ^ w.mult ≠ 0 :=
    pow_ne_zero _ (w.val.pos hx).ne'
  have hb (v : FinitePlace K) (_ : v ∈ S) : v x ≠ 0 := (v.val.pos hx).ne'
  have hp := congrArg log h
  rw [log_mul (Finset.prod_ne_zero_iff.mpr ha) (Finset.prod_ne_zero_iff.mpr hb),
    log_prod ha, log_prod hb, log_one] at hp
  simpa only [log_pow] using hp

/-- Twice the sum at infinity dominates the finite chordal energy after
paying for the local coefficient bounds. -/
theorem determinant_comparison (z : ι → K) (M : Matrix ι ι K) (hd : M.det ≠ 0)
    (S : Finset (FinitePlace K)) (hs : (FinitePlace.hasFiniteMulSupport hd).toFinset ⊆ S)
    (c : FinitePlace K → K) (hc : ∀ v ∈ S, c v ≠ 0)
    (A : InfinitePlace K → ℝ) (ha : ∀ w, 0 < A w)
    (hl : ∀ v ∈ S, ∀ i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ v (c v)) ∧
      ∀ j, f.eval (z j) = M i j)
    (hr : ∀ v ∈ S, ∀ i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ v (c v)) ∧
      ∀ j, f.eval ((z j)⁻¹) = M i j) :
    -(∑ v ∈ S, log (chordalProduct v.val z)) - 2 * (Fintype.card ι : ℝ) *
        ((∑ v ∈ S, log (v (c v))) + ∑ w, (w.mult : ℝ) * log (A w)) ≤
      2 * ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w M.det / A w ^ Fintype.card ι) := by
  have hfin (v : FinitePlace K) (hv : v ∈ S) :
      2 * (log (v M.det) - (Fintype.card ι : ℝ) * log (v (c v))) ≤
        log (chordalProduct v.val z) := by
    have h := chordal_det_bound v.val (FinitePlace.add_le v) z M (c v) (hc v hv) (hl v hv) (hr v hv)
    have hpos := pow_pos (div_pos (v.val.pos hd) (pow_pos (v.val.pos (hc v hv)) (Fintype.card ι))) 2
    have hlog := log_le_log hpos h
    rw [log_pow, log_div (v.val.pos hd).ne' (pow_ne_zero _ (v.val.pos (hc v hv)).ne'),
      log_pow, Nat.cast_ofNat] at hlog
    exact hlog
  have hsum := Finset.sum_le_sum hfin
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have harch (w : InfinitePlace K) :
      (w.mult : ℝ) * log (w M.det / A w ^ Fintype.card ι) =
        w.mult * log (w M.det) - (Fintype.card ι : ℝ) * (w.mult * log (A w)) := by
    rw [log_div (show w M.det ≠ 0 from (w.val.pos hd).ne') (pow_ne_zero _ (ha w).ne'), log_pow]
    ring
  simp_rw [harch]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith only [hsum, determinant_product_formula hd S hs]

end Schinzel
