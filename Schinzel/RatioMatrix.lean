module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# An integral determinant bound

An entrywise bound at each complex embedding bounds every term of the
Leibniz expansion by the corresponding power of the entry bound. Summing
over permutations gives the same estimate at all embeddings.
-/

namespace Schinzel

theorem bounded_det {L ι : Type*} [Field L] [NumberField L] [Fintype ι] [DecidableEq ι]
    {B : ℝ} (_hb : 1 ≤ B) (M : Matrix ι ι L) (hi : ∀ i j, IsIntegral ℤ (M i j))
    (ha : ∀ σ : L →+* ℂ, ∀ i j, ‖σ (M i j)‖ ≤ B) :
    IsIntegral ℤ M.det ∧ ∀ σ : L →+* ℂ, ‖σ M.det‖ ≤
      (Nat.factorial (Fintype.card ι) : ℝ) * B ^ Fintype.card ι := by
  refine ⟨IsIntegral.det hi, fun σ => ?_⟩
  rw [RingHom.map_det, Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, B ^ Fintype.card ι := by
      refine Finset.sum_le_sum fun τ _ => ?_
      rw [norm_units_zsmul, norm_prod]
      calc
        _ ≤ ∏ _ : ι, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun i _ => ha σ (τ i) i)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end Schinzel
