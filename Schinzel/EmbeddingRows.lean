module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-! # Independent rows of embeddings and the coefficients they recover -/

open Matrix Module

namespace Schinzel

variable {K E L ι : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Fintype ι] [DecidableEq ι]

/-- A linearly independent family in a finite separable extension admits a
nonsingular matrix of conjugates in every normal overfield. -/
theorem embedding_rows [FiniteDimensional K E] [Algebra.IsSeparable K E] [_root_.Normal K L]
    [Algebra E L] [IsScalarTower K E L] (x : ι → E) (hx : LinearIndependent K x) :
    ∃ σ : ι → (E →ₐ[K] L), (Matrix.of fun i j => (σ i) (x j)).det ≠ 0 := by
  classical
  -- Dedekind independence and separability make the embeddings a basis of the dual.
  have heq : Fintype.card (E →ₐ[K] L) = finrank K E := by
    apply AlgHom.card_of_splits
    intro z
    rw [← minpoly.algHom_eq _ (IsScalarTower.toAlgHom K E L).injective]
    exact Normal.splits' _
  have hspan : Submodule.span L (Set.range (AlgHom.toLinearMap :
      (E →ₐ[K] L) → E →ₗ[K] L)) = ⊤ := by
    apply (linearIndependent_algHom_toLinearMap K E L).span_eq_top_of_card_eq_finrank'
    rw [heq, Module.finrank_linearMap_self]
  -- Prescribing values on the given family extends to a linear map on E.
  let ev : (E →ₗ[K] L) →ₗ[L] (ι → L) := {
    toFun := fun f i => f (x i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hev : Function.Surjective ev := by
    intro y
    let I := hx.linearIndepOn_id.extend (Set.subset_univ _)
    let b : Basis I K E := .extend hx.linearIndepOn_id
    let j (i : ι) : I := ⟨x i, hx.linearIndepOn_id.subset_extend _ (Set.mem_range_self i)⟩
    have hj : Function.Injective j := fun _ _ h => hx.injective (congrArg Subtype.val h)
    let w : I → L := Function.extend j y 0
    refine ⟨b.constr K w, funext fun i => ?_⟩
    have hji : b (j i) = x i := Basis.extend_apply_self hx.linearIndepOn_id (j i)
    change b.constr K w (x i) = y i
    rw [← hji, Basis.constr_basis]
    exact hj.extend_apply _ _ _
  let v : (E →ₐ[K] L) → ι → L := fun σ i => σ (x i)
  have hsp : Submodule.span L (Set.range v) = ⊤ := by
    change Submodule.span L (Set.range (ev ∘ (AlgHom.toLinearMap :
      (E →ₐ[K] L) → E →ₗ[K] L))) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hspan, Submodule.map_top,
      LinearMap.range_eq_top.mpr hev]
  -- Extract a basis from the spanning rows.
  obtain ⟨κ, a, _, hsp', hlin⟩ := exists_linearIndependent' L v
  have : Finite κ := hlin.finite
  let _ : Fintype κ := Fintype.ofFinite κ
  let B : Basis κ L (ι → L) := Basis.mk hlin (hsp'.trans hsp).ge
  have hcard : Fintype.card ι = Fintype.card κ := by
    simpa using Module.finrank_eq_card_basis B
  let e : ι ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ?_⟩
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_row_iff]
  exact hlin.comp e e.injective

/-- Replacing column `j` by the image of a linear combination multiplies
the determinant by the coefficient of `x j`. No division is required. -/
theorem cramer_coeff (x : ι → E) (σ : ι → E →ₐ[K] L) (y : E) (c : ι → K)
    (hy : y = ∑ i, algebraMap K E (c i) * x i) (j : ι) :
    ((Matrix.of fun i k => σ i (x k)).updateCol j (fun i => σ i y)).det =
      algebraMap K L (c j) * (Matrix.of fun i k => σ i (x k)).det := by
  let M := Matrix.of fun i k => σ i (x k)
  let d : ι → L := fun i => algebraMap K L (c i)
  have h : (fun i => σ i y) = M *ᵥ d := by
    funext i
    rw [hy, map_sum, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, (σ i).commutes, mul_comm]
    rfl
  change (M.updateCol j (fun i => σ i y)).det = d j * M.det
  rw [← Matrix.cramer_apply, h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    mul_comm]

end Schinzel
