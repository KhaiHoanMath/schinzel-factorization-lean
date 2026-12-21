module

public import Schinzel.EvaluationRestriction
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

/-!
# Normalizing and restricting the evaluation determinant

The absolute value of the determinant is divided by a^d when every
entry is divided by a. This form is convenient for applying the
discriminant bound at an infinite place.
-/

namespace Schinzel
open Matrix Real

variable {L ι τ : Type*} [Field L] [Fintype ι] {d : ℕ}

theorem normalized_minor (A : Matrix (Fin d) (Fin d) L) (ha : A.det ≠ 0)
    (φ : L →+* ℂ) (a : ℝ) (ha0 : 0 < a) (hA : ∀ i j, ‖φ (A i j)‖ ≤ a)
    (e : Fin d ≃ (ι ⊕ τ)) (p : ι → Fin d → L)
    (hp : ∀ i j, A (e.symm (.inl i)) j = p i j) (S : Finset (Fin d)) :
    ∃ (I : Finset (Fin d)) (u : ↥I ↪ ι), I ⊆ S ∧
      Fintype.card ι ≤ I.card + (d - S.card) ∧
      (Matrix.of fun i j : ↥I => φ (p (u i) j) / (a : ℂ)).det ≠ 0 ∧
      log (‖φ A.det‖ / a ^ d) - ((d - I.card : ℕ) : ℝ) * log d ≤
        log ‖(Matrix.of fun i j : ↥I => φ (p (u i) j) / (a : ℂ)).det‖ := by
  classical
  let P (i : ι) (j : Fin d) := φ (p i j) / (a : ℂ)
  let R (i : τ) (j : Fin d) := φ (A (e.symm (.inr i)) j) / (a : ℂ)
  let M := Matrix.of fun i => Sum.elim P R (e i)
  have hentry (i j : Fin d) : M i j = φ (A i j) / (a : ℂ) := by
    obtain ⟨i', rfl⟩ := e.symm.surjective i
    cases i' <;> simp [M, P, R, hp]
  have hm : M = (a : ℂ)⁻¹ • φ.mapMatrix A := by
    ext i j
    rw [hentry, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rfl
  have hdet : ‖M.det‖ = ‖φ A.det‖ / a ^ d := by
    rw [hm, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det, norm_mul,
      norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha0.le,
      inv_pow, div_eq_inv_mul]
  have hne : M.det ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hdet]
    exact div_pos (norm_pos_iff.mpr ((map_ne_zero φ).mpr ha)) (pow_pos ha0 _)
  have hb (i j : Fin d) : ‖M i j‖ ≤ 1 := by
    rw [hentry, norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le, div_le_one ha0]
    exact hA i j
  rw [← hdet]
  exact restrict_evaluation_matrix P R e hne hb S

end Schinzel
