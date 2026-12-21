module

public import Schinzel.EvaluationGramCompletion
public import Schinzel.Grid

@[expose] public section

/-!
# Completion from a fixed regular grid

For m available powers on each sheet take the m unit roots. Their
evaluation columns form a Fourier matrix. The trace argument applies
to the sum of these Fourier matrices over the sheets, so the loss
depends only on how many columns have to be supplied.
-/

noncomputable section
namespace Schinzel
open Matrix
open scoped ComplexConjugate

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  {m : ℕ} [NeZero m]

def gridResidue (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun j := j.val
  invFun k := ⟨k.val, k.val_lt⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv k := ZMod.natCast_zmod_val k

def gridNode (j : Fin m) : ℂ := ZMod.stdAddChar (gridResidue m j)

theorem norm_gridNode (j : Fin m) : ‖gridNode j‖ = 1 := by
  rw [gridNode, ZMod.stdAddChar_apply, Circle.norm_coe]

theorem gridNode_injective : Function.Injective (gridNode (m := m)) :=
  ZMod.injective_stdAddChar.comp (gridResidue m).injective

theorem gridNode_pow (j l : Fin m) :
    gridNode j ^ l.val = ZMod.stdAddChar (gridResidue m j * gridResidue m l) := by
  rw [gridNode, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  rfl

theorem gridNode_orthogonal (l k : Fin m) :
    (∑ j : Fin m, gridNode j ^ l.val * conj (gridNode j ^ k.val)) =
      if l = k then (m : ℂ) else 0 := by
  simp_rw [gridNode_pow]
  have h := Grid.orthogonality (gridResidue m l) (gridResidue m k)
  rw [← (gridResidue m).sum_comp] at h
  simpa only [(gridResidue m).injective.eq_iff] using h

def gridBasis (σ : Type*) [DecidableEq σ] (m : ℕ) [NeZero m] :
    Matrix (σ × Fin m) (σ × Fin m) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then gridNode j.2 ^ i.2.val else 0

theorem gridBasis_mul (σ : Type*) [DecidableEq σ] [Fintype σ] (m : ℕ) [NeZero m] :
    gridBasis σ m * (gridBasis σ m)ᴴ = (m : ℂ) • (1 : Matrix (σ × Fin m) (σ × Fin m) ℂ) := by
  ext ⟨s, l⟩ ⟨t, k⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · by_cases h : s = t
    · subst t
      simpa [gridBasis, Matrix.one_apply] using gridNode_orthogonal l k
    · simp [gridBasis, h, Ne.symm h]
  · intro r _ hr
    simp [gridBasis, Ne.symm hr]
  · simp

/-- The grid may be fixed in advance. The chosen nodes within each
sheet are distinct because the enlarged matrix has independent columns. -/
theorem grid_completion (W : Matrix (σ × Fin m) ι ℂ) (hg : (Wᴴ * W).det ≠ 0)
    (r : ℕ) (hsize : Fintype.card ι + r = Fintype.card σ * m) :
    ∃ f : Fin r ↪ σ × Fin m,
      let B := fromCols W ((gridBasis σ m).submatrix id f)
      (Bᴴ * B).det ≠ 0 ∧
      ‖(Wᴴ * W).det‖ ≤ (Fintype.card σ * (m : ℝ)) ^ r * ‖(Bᴴ * B).det‖ := by
  have hm : 1 ≤ ‖(m : ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast NeZero.pos m
  obtain ⟨f, hne, hle⟩ := gram_completion _ _ (gridBasis_mul σ m) hm r W hg (by simpa using hsize)
  let B := fromCols W ((gridBasis σ m).submatrix id f)
  have hu : IsUnit (Bᴴ * B) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
  have hli : LinearIndependent ℂ B.col := by
    apply Matrix.mulVec_injective_iff.mp
    intro x y hxy
    apply mulVec_injective_of_isUnit hu
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  have hi : Function.Injective f := by
    intro i j he
    apply Sum.inr_injective (α := ι)
    apply hli.injective
    funext a
    change gridBasis σ m a (f i) = gridBasis σ m a (f j)
    rw [he]
  refine ⟨⟨f, hi⟩, hne, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hle
  exact hle

end Schinzel
end
