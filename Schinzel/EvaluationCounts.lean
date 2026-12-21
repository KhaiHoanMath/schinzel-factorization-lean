module

public import Schinzel.EvaluationSheets
public import Schinzel.EvaluationApproximation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Capacity of an individual sheet

A nonsingular Gram matrix forces the columns on each sheet to be
independent in the space of dimension h+2P spanned by its powers.
-/

namespace Schinzel
open Matrix

variable {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]

theorem supported_sheet_card_le [Fintype ι] {m : ℕ} (W : Matrix (σ × Fin m) ι ℂ)
    (s : ι → σ) (hW : ∀ i j, i.1 ≠ s j → W i j = 0)
    (hg : (Wᴴ * W).det ≠ 0) (t : σ) :
    Fintype.card {j : ι // s j = t} ≤ m := by
  have hu : IsUnit (Wᴴ * W) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hg)
  have hli : LinearIndependent ℂ W.col := by
    apply Matrix.mulVec_injective_iff.mp
    intro x y hxy
    apply mulVec_injective_of_isUnit hu
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  let embed : (Fin m → ℂ) →ₗ[ℂ] (σ × Fin m → ℂ) :=
    { toFun := fun x r => if r.1 = t then x r.2 else 0
      map_add' := by
        intro x y
        funext r
        by_cases h₀ : r.1 = t <;> simp [h₀]
      map_smul' := by
        intro c x
        funext r
        by_cases h₀ : r.1 = t <;> simp [h₀] }
  let v (j : {j : ι // s j = t}) (k : Fin m) := W (t, k) j.val
  have hv : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp embed
    have he : embed ∘ v = W.col ∘ (Subtype.val : {j : ι // s j = t} → ι) := by
      funext j r
      change (if r.1 = t then W (t, r.2) j.val else 0) = W r j.val
      rcases r with ⟨b,k⟩
      by_cases h : b = t
      · simp [h]
      · simp [h, hW (b,k) j.val (by simpa [j.property] using h)]
    rw [he]
    exact hli.comp _ Subtype.val_injective
  simpa using hv.fintype_card_le_finrank

theorem sheet_card_le (h P : ℕ) (s : ι → σ) (z : ι → ℂ) (T : Finset ι)
    (hg : (selectedGram (sheetPowers h P s z) T).det ≠ 0) (t : σ) :
    Fintype.card {j : ↥T // s j = t} ≤ h+2*P := by
  apply supported_sheet_card_le ((sheetPowers h P s z).submatrix id ((↑) : ↥T → ι))
    (fun i => s i) _ hg t
  intro i j hne
  simp [sheetPowers, hne]

end Schinzel
