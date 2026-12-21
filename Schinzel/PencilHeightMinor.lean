module

public import Schinzel.PencilHeight
public import Schinzel.PencilMinor

@[expose] public section

/-!
# Height bound for parameters detected by a rectangular pencil

The same nonzero minor controls all selected parameters. Bounds on the
entries suffice because the dual vectors never enter this minor.
-/

noncomputable section
namespace Schinzel.Pencil
open Polynomial Matrix NumberField Real

variable {K μ ι α : Type*} [Field K] [NumberField K] [Fintype μ] [Fintype ι] [Fintype α]

/-- The cost is linear in the number of rows up to a logarithm, even
when several independent points have the same parameter. -/
theorem sum_pointHeight_le (M : Matrix μ ι K[X]) (t : α → K) (L H : α → μ → K)
    (hL : ∀ a j, L a ⬝ᵥ (fun i => (M i j).eval (t a)) = 0)
    (hd : ∀ a, L a ⬝ᵥ H a ≠ 0) (ho : ∀ a b, a ≠ b → L a ⬝ᵥ H b = 0)
    (hH : ∀ a, ∃ u : ι → K[X], M *ᵥ u = fun i => (X - C (t a)) * C (H a i))
    (a : InfinitePlace K → ℝ) (b : FinitePlace K → ℝ)
    (ha : ∀ w, 1 ≤ a w) (hb : ∀ v, 1 ≤ b v) (hs : Function.HasFiniteMulSupport b)
    (hdeg : ∀ i j, (M i j).natDegree ≤ 1)
    (harch : ∀ w : InfinitePlace K, ∀ i j k, w ((M i j).coeff k) ≤ a w)
    (hfin : ∀ v : FinitePlace K, ∀ i j k, v ((M i j).coeff k) ≤ b v) :
    ∑ i, pointHeight (t i) ≤ (Fintype.card μ : ℝ) *
      (log ((Fintype.card μ : ℝ)+1) + log 2 + pencilHeight a b) := by
  obtain ⟨n, r, c, hn, hp, he⟩ := exists_minor M t L H hL hd ho hH
  have hm := sum_pointHeight_le_pencil (M.submatrix r c) t a b ha hb hs hp he
    (fun i j ↦ hdeg (r i) (c j)) (fun w i j ↦ harch w (r i) (c j))
    (fun v i j ↦ hfin v (r i) (c j))
  rw [Fintype.card_fin] at hm
  refine hm.trans (mul_le_mul (Nat.cast_le.mpr hn) ?_ ?_ (Nat.cast_nonneg _))
  · gcongr
  exact add_nonneg (add_nonneg (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    (log_nonneg (by norm_num))) (pencilHeight_nonneg a b ha hb)

end Schinzel.Pencil
