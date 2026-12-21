module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

@[expose] public section

/-!
# Integral families and the absolute discriminant

For a family of algebraic integers of size [E : ℚ], the discriminant
differs from that of E by the square of an integer. The family may be
dependent, in which case the coordinate determinant vanishes.
-/

namespace Schinzel
open NumberField Module

theorem discr_integral_family {E : Type*} [Field E] [NumberField E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → E)
    (hd : Fintype.card ι = Module.finrank ℚ E) (hi : ∀ i, IsIntegral ℤ (b i)) :
    ∃ m : ℤ, Algebra.discr ℚ b = (m : ℚ)^2 * (NumberField.discr E : ℚ) := by
  let u := RingOfIntegers.restrict b hi
  have hcard := (Module.finrank_eq_card_basis (integralBasis E)).symm.trans hd.symm
  let e : Basis ι ℤ (𝓞 E) :=
    (RingOfIntegers.basis E).reindex (Fintype.equivOfCardEq hcard)
  refine ⟨(e.toMatrix u).det, ?_⟩
  have hZ : Algebra.discr ℤ u = (e.toMatrix u).det^2 * NumberField.discr E := by
    conv => lhs; rw [← e.toMatrix_map_vecMul u]
    rw [Algebra.discr_of_matrix_vecMul, NumberField.discr_eq_discr]
  have htrace : Algebra.traceMatrix ℚ b =
      (algebraMap ℤ ℚ).mapMatrix (Algebra.traceMatrix ℤ u) := by
    ext i j : 2
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.traceForm_apply]
    exact Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (u i * u j)
  calc
    _ = algebraMap ℤ ℚ (Algebra.discr ℤ u) := by
      rw [Algebra.discr_def, htrace, Algebra.discr_def, RingHom.map_det]
    _ = _ := by rw [hZ, map_mul, map_pow]; rfl

end Schinzel
