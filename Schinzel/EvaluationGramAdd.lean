module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Adding a column to a rectangular evaluation matrix

For a square matrix V with orthogonal rows of common squared norm m,
sum the Gram determinants obtained by appending a single column of V.
The Schur complement reduces the sum to a trace. For a Fourier matrix
this allows completion from equally spaced circle points.
-/

noncomputable section
namespace Schinzel
open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def adjoinColumn (W : Matrix κ ι ℂ) (V : Matrix κ κ ℂ) (j : κ) : Matrix κ (ι ⊕ Unit) ℂ :=
  Matrix.fromCols W (Matrix.of fun i (_ : Unit) => V i j)

omit [DecidableEq κ] in
private theorem adjoinColumn_det (W : Matrix κ ι ℂ) (V : Matrix κ κ ℂ)
    (hg : (Wᴴ * W).det ≠ 0) (j : κ) :
    ((adjoinColumn W V j)ᴴ * adjoinColumn W V j).det = (Wᴴ * W).det *
      (Vᴴ * V - Vᴴ * W * (Wᴴ * W)⁻¹ * (Wᴴ * V)) j j := by
  have hu : IsUnit (Wᴴ * W) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hg)
  let _ := hu.invertible
  rw [adjoinColumn, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_unique (n := Unit)]
  simp only [Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]

theorem adjoinColumn_sum (W : Matrix κ ι ℂ) (V : Matrix κ κ ℂ)
    (hg : (Wᴴ * W).det ≠ 0) (m : ℂ) (hv : V * Vᴴ = m • (1 : Matrix κ κ ℂ)) :
    (∑ j, ((adjoinColumn W V j)ᴴ * adjoinColumn W V j).det) =
      (Wᴴ * W).det * (m * (Fintype.card κ - (Fintype.card ι : ℂ))) := by
  have hu := isUnit_iff_ne_zero.mpr hg
  simp_rw [adjoinColumn_det W V hg]
  rw [← Finset.mul_sum]
  congr 1
  change trace (Vᴴ * V - Vᴴ * W * (Wᴴ * W)⁻¹ * (Wᴴ * V)) = _
  rw [trace_sub, trace_mul_comm Vᴴ V, hv, trace_smul, trace_one, smul_eq_mul]
  rw [trace_mul_cycle, ← Matrix.mul_assoc, Matrix.mul_assoc Wᴴ V, hv,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_nonsing_inv _ hu, trace_smul, trace_one, smul_eq_mul, mul_sub]

/-- A selected column has squared volume at least the average
given by the exact trace identity. -/
theorem adjoinColumn_large (W : Matrix κ ι ℂ) (V : Matrix κ κ ℂ)
    (hg : (Wᴴ * W).det ≠ 0) (m : ℂ) (hv : V * Vᴴ = m • (1 : Matrix κ κ ℂ))
    (hm : 0 < ‖m‖) (hd : Fintype.card ι < Fintype.card κ) :
    ∃ j : κ, ((adjoinColumn W V j)ᴴ * adjoinColumn W V j).det ≠ 0 ∧
      ‖(Wᴴ * W).det‖ * (‖m‖ * ((Fintype.card κ : ℝ) - Fintype.card ι)) ≤
        (Fintype.card κ : ℝ) * ‖((adjoinColumn W V j)ᴴ * adjoinColumn W V j).det‖ := by
  have hd' : (Fintype.card ι : ℝ) < Fintype.card κ := Nat.cast_lt.mpr hd
  have : Nonempty κ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hd)
  let f (j : κ) := ((adjoinColumn W V j)ᴴ * adjoinColumn W V j).det
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖f j‖) Finset.univ_nonempty
  have hb : ‖(Wᴴ * W).det‖ * (‖m‖ * ((Fintype.card κ : ℝ) - Fintype.card ι)) ≤
      (Fintype.card κ : ℝ) * ‖f j‖ := by
    calc
      _ = ‖∑ j, f j‖ := by
        dsimp only [f]
        rw [adjoinColumn_sum W V hg m hv, norm_mul, norm_mul, ← Complex.ofReal_natCast,
          ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hd'.le)]
      _ ≤ ∑ _ : κ, ‖f j‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum hj)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp := (mul_pos (norm_pos_iff.mpr hg) (mul_pos hm (sub_pos.mpr hd'))).trans_le hb
  exact ⟨j, norm_ne_zero_iff.mp (right_ne_zero_of_mul hp.ne'), hb⟩

end Schinzel
end
