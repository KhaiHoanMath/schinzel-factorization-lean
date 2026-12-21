module

public import Schinzel.RatioMatrix
public import Schinzel.RatioDescent
public import Schinzel.EmbeddingRows
public import Mathlib.FieldTheory.Normal.Closure

@[expose] public section

/-!
# Height of a coordinate in a basis of bounded algebraic numbers

A nonsingular minor of the conjugate rows computes a ground-field
coordinate as a ratio of integral determinants. Relative norms remove
the auxiliary normal extension without a loss depending on its degree.
-/

namespace Schinzel
open Module Matrix
variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [Fintype ι] [DecidableEq ι]

theorem coordinate_height {B : ℝ} (hb : 1 ≤ B)
    (x : ι → E) (hx : LinearIndependent K x) (y : E) (c : ι → K)
    (hy : y = ∑ i, algebraMap K E (c i) * x i)
    (hi : ∀ i, IsIntegral ℤ (x i)) (hiy : IsIntegral ℤ y)
    (ha : ∀ σ : E →+* ℂ, ∀ i, ‖σ (x i)‖ ≤ B)
    (hay : ∀ σ : E →+* ℂ, ‖σ y‖ ≤ B) (j : ι) :
    Height.mulHeight₁ (c j) ≤
      ((Nat.factorial (Fintype.card ι) : ℝ) * B ^ Fintype.card ι) ^ finrank ℚ K := by
  let _ := Algebra.IsAlgebraic.trans K E (AlgebraicClosure E)
  let _ : IsAlgClosure K (AlgebraicClosure E) := ⟨inferInstance, inferInstance⟩
  let L := IntermediateField.normalClosure K E (AlgebraicClosure E)
  let _ : NumberField L := NumberField.of_module_finite K L
  obtain ⟨σ, hσ⟩ := embedding_rows (L := L) x hx
  let M := Matrix.of fun i k => σ i (x k)
  have hM : ∀ i k, IsIntegral ℤ (M i k) :=
    fun i k => (hi k).map (σ i).toRingHom.toIntAlgHom
  have hM' : ∀ τ : L →+* ℂ, ∀ i k, ‖τ (M i k)‖ ≤ B :=
    fun τ i k => ha (τ.comp (σ i).toRingHom) k
  obtain ⟨hd, hd'⟩ := bounded_det hb M hM hM'
  let N := M.updateCol j (fun i => σ i y)
  have hN : ∀ i k, IsIntegral ℤ (N i k) := by
    intro i k
    by_cases h : k = j
    · subst k
      rw [show N i j = σ i y from Matrix.updateCol_self ..]
      exact hiy.map (σ i).toRingHom.toIntAlgHom
    · simpa [N, h] using hM i k
  have hN' : ∀ τ : L →+* ℂ, ∀ i k, ‖τ (N i k)‖ ≤ B := by
    intro τ i k
    by_cases h : k = j
    · subst k
      rw [show N i j = σ i y from Matrix.updateCol_self ..]
      exact hay (τ.comp (σ i).toRingHom)
    · simpa [N, h] using hM' τ i k
  obtain ⟨he, he'⟩ := bounded_det hb N hN hN'
  have hcr : N.det = algebraMap K L (c j) * M.det := cramer_coeff x σ y c hy j
  rw [hcr] at he he'
  have hf : 1 ≤ (Nat.factorial (Fintype.card ι) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  exact ratio_height_descent (one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hb))
    hσ hd he (fun τ => ⟨hd' τ, he' τ⟩)

end Schinzel
