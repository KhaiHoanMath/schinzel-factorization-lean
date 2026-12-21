module

public import Schinzel.WeightBand
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Determinant bounds with row and column weights

In a Leibniz term each row contributes its shift exactly once, so
every permutation gives the same interval for the exponents. The
resulting width depends only on the widths of the column intervals.
-/

namespace Schinzel
open Polynomial

theorem det_weightBand {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (q : ℕ) (lo hi w : ι → ℤ) (M : Matrix ι ι K[X])
    (h : ∀ i j, WeightBand q (lo j + w i) (hi j + w i) (M i j)) :
    WeightBand q ((∑ j, lo j) + ∑ i, w i) ((∑ j, hi j) + ∑ i, w i) M.det := by
  rw [Matrix.det_apply]
  apply WeightBand.sum
  intro σ _
  have hp := WeightBand.prod (s := Finset.univ) (f := fun j => M (σ j) j)
    (l := fun j => lo j + w (σ j)) (u := fun j => hi j + w (σ j)) (fun j _ => h (σ j) j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ w] at hp
  exact hp.smul _

end Schinzel
