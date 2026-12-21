module

public import Schinzel.EvaluationRestriction
public import Schinzel.InfiniteDeterminant
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Perturbing a large minor

Expand each row into an approximate row and an error row. The largest
term controls the original determinant up to a factor 2^d. Extract the
small parameter from every error row in that term. A Hadamard bound
then limits the number of error rows to delete.
-/

namespace Schinzel
open Matrix Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem mixed_det (A B : Matrix ι ι ℂ) :
    ∃ S : Finset ι, ‖A.det‖ ≤ 2 ^ Fintype.card ι *
      ‖(Matrix.of (S.piecewise (A - B) B)).det‖ := by
  let f (S : Finset ι) := (Matrix.of (S.piecewise (A - B) B)).det
  have he : A.det = ∑ S, f S := by
    have h := (detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ).map_add_univ (A - B) B
    have hab : ((A - B : Matrix ι ι ℂ) : ι → ι → ℂ) + (B : ι → ι → ℂ) = A := by
      funext i j
      exact sub_add_cancel (A i j) (B i j)
    exact (congrArg (detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ) hab.symm).trans h
  obtain ⟨S, _, hS⟩ := Finset.exists_max_image Finset.univ (fun S => ‖f S‖)
    Finset.univ_nonempty
  refine ⟨S, ?_⟩
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Finset ι, ‖f S‖ := Finset.sum_le_sum hS
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]

/-- After normalization the entries of M are at most one in modulus.
Outside the error set S its rows are those of B divided by two. -/
theorem scaled_mixed_det (A B : Matrix ι ι ℂ) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hB : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    ∃ (S : Finset ι) (M : Matrix ι ι ℂ), (∀ i j, ‖M i j‖ ≤ 1) ∧
      (∀ i ∉ S, ∀ j, M i j = B i j / 2) ∧
      ‖A.det‖ ≤ 4 ^ Fintype.card ι * ε ^ S.card * ‖M.det‖ := by
  obtain ⟨S, hS⟩ := mixed_det A B
  let c (i : ι) : ℂ := 2 * (if i ∈ S then (ε : ℂ) else 1)
  let D := Matrix.of (S.piecewise (A - B) B)
  let M := Matrix.of fun i j => D i j / c i
  have hc (i : ι) : c i ≠ 0 := by
    dsimp [c]
    split <;> simp [hε.ne']
  refine ⟨S, M, ?_, ?_, hS.trans ?_⟩
  · intro i j
    rw [show M i j = D i j / c i from rfl, norm_div, div_le_one (norm_pos_iff.mpr (hc i))]
    by_cases hi : i ∈ S
    · simp only [D, Matrix.of_apply, Finset.piecewise, hi, ↓reduceIte, Matrix.sub_apply,
        c, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact (hB i j).trans (by linarith)
    · simp only [D, Matrix.of_apply, Finset.piecewise, hi, ↓reduceIte, c, mul_one, Complex.norm_two]
      have h := norm_sub_le (A i j) (A i j - B i j)
      rw [sub_sub_cancel] at h
      linarith [hB i j, hA i j]
  · intro i hi j
    simp [M, D, Finset.piecewise, hi, c]
  · have he : D.det = (∏ i, c i) * M.det := by
      have hm : (fun i => c i • M i) = (D : ι → ι → ℂ) := by
        funext i j
        rw [Pi.smul_apply, smul_eq_mul]
        exact mul_div_cancel₀ (D i j) (hc i)
      have h := (detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ).map_smul_univ c M
      rw [hm, smul_eq_mul] at h
      exact h
    have hp : ∏ i, c i = 2 ^ Fintype.card ι * (ε : ℂ) ^ S.card := by
      dsimp only [c]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.prod_ite_mem S (fun _ => (ε : ℂ)), Finset.prod_const]
    change 2 ^ Fintype.card ι * ‖D.det‖ ≤ _
    rw [he, hp, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg hε.le, ← mul_assoc, ← mul_assoc, ← mul_pow]
    norm_num

end Schinzel
