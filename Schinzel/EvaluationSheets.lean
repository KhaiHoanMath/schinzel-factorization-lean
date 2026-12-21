module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# The coefficient and evaluation matrices of the sheets

The columns are partitioned into sheets. On each sheet the function
in a row is specified by 2P+1 Laurent coefficients and a shift below
h. Padding the shifted coefficient vectors by zero gives the common
width h+2P and preserves their squared norms.
-/

noncomputable section
namespace Schinzel
open Matrix

variable {ι σ : Type*} {h P : ℕ}

def sheetShift (P : ℕ) (l : Fin h) : Fin (2*P+1) ↪ Fin (h+2*P) where
  toFun j := ⟨l.val + j.val, by omega⟩
  inj' := by
    intro i j he
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val he)

/-- Extend a vector of Laurent coefficients by zero after translating
its support. -/
def sheetCoefficients (l : ι → Fin h) (p : ι → σ → Fin (2*P+1) → ℂ) :
    Matrix ι (σ × Fin (h+2*P)) ℂ :=
  Matrix.of fun i s => Function.extend (sheetShift P (l i)) (p i s.1) (fun _ => 0) s.2

variable [DecidableEq σ]

/-- The block matrix of powers on the sheets. -/
def sheetPowers (h P : ℕ) (s : ι → σ) (z : ι → ℂ) : Matrix (σ × Fin (h+2*P)) ι ℂ :=
  Matrix.of fun r j =>
    if r.1 = s j then (z j) ^ ((r.2.val : ℤ) - P) else 0

variable [Fintype σ]

theorem sheet_product (l : ι → Fin h) (p : ι → σ → Fin (2*P+1) → ℂ)
    (s : ι → σ) (z : ι → ℂ) (i j : ι) :
    (sheetCoefficients l p * sheetPowers h P s z) i j =
      ∑ k : Fin (2*P+1), p i (s j) k * z j ^ (((l i).val : ℤ) + k.val - P) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (s j)]
  · symm
    refine Fintype.sum_of_injective (sheetShift P (l i)) (sheetShift P (l i)).injective
      _ _ ?_ ?_
    · intro k hk
      rw [sheetCoefficients, Matrix.of_apply,
        Function.extend_apply' _ _ _ hk, zero_mul]
    · intro k
      simp only [sheetCoefficients, sheetPowers, Matrix.of_apply,
        (sheetShift P (l i)).injective.extend_apply, ↓reduceIte]
      rw [show (sheetShift P (l i) k).val = (l i).val + k.val from rfl, Nat.cast_add]
  · intro t _ ht
    simp [sheetPowers, ht]
  · simp

omit [DecidableEq σ] in
theorem sheet_row_bound (l : ι → Fin h) (p : ι → σ → Fin (2*P+1) → ℂ)
    {R : ℝ} (hb : ∀ i t, ∑ k, ‖p i t k‖ ^ 2 ≤ R) (i : ι) :
    ∑ r, ‖sheetCoefficients l p i r‖ ^ 2 ≤ R * Fintype.card σ := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : σ, R := by
      refine Finset.sum_le_sum fun t _ => ?_
      refine le_trans (le_of_eq ?_) (hb i t)
      symm
      refine Fintype.sum_of_injective (sheetShift P (l i)) (sheetShift P (l i)).injective
        _ _ ?_ ?_
      · intro k hk
        rw [sheetCoefficients, Matrix.of_apply, Function.extend_apply' _ _ _ hk]
        simp
      · intro k
        simp [sheetCoefficients, (sheetShift P (l i)).injective.extend_apply]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end Schinzel
