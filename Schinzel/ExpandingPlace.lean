module

public import Schinzel.FiniteGauss
public import Schinzel.IntegralPlaces
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

/-!
# An expanding absolute value

An algebraic number of infinite multiplicative order expands at some
absolute value of the algebraic closure. We extend the finite and complex
places of its field of definition and apply Kronecker's theorem there.
-/

noncomputable section
namespace Schinzel
open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The finite places test integrality, and the complex places then test
the hypothesis of Kronecker's theorem. Each test can be performed after
extending to any algebraic field extension. -/
theorem finite_order_of_bounded_places {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {x : K} (hx : x ≠ 0)
    (h : ∀ ν : AbsoluteValue E ℝ, ν (algebraMap K E x) ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ x ^ k = 1 := by
  have hfin (v : FinitePlace K) : v x ≤ 1 := by
    obtain ⟨w, _, hw⟩ := exists_gauss_extension v
    let ι : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    have he := h (w.comp ι.toRingHom.injective)
    change w (ι (algebraMap K E x)) ≤ 1 at he
    rwa [ι.commutes, hw] at he
  have hint : IsIntegral ℤ x := by
    obtain ⟨y, hy⟩ := finitePlace_le_one_iff.mp hfin
    rw [← hy]
    exact y.isIntegral_coe
  have harch : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ 1 := by
    intro σ
    let _ : Algebra K ℂ := σ.toAlgebra
    let ι : E →ₐ[K] ℂ := IsAlgClosed.lift
    have he := h (NumberField.place ι.toRingHom)
    change ‖ι (algebraMap K E x)‖ ≤ 1 at he
    rw [ι.commutes] at he
    exact he
  obtain ⟨k, hk, hpow⟩ := Embeddings.pow_eq_one_of_norm_le_one K ℂ hx hint harch
  exact ⟨k, hk, hpow⟩

/-- Every nontorsion unit of the algebraic closure expands at some place. -/
theorem exists_expanding_place {z : (AlgebraicClosure K)ˣ}
    (hnt : ¬ ∃ k : ℕ, 0 < k ∧ z ^ k = 1) :
    ∃ ν : AbsoluteValue (AlgebraicClosure K) ℝ, 1 < ν (z : AlgebraicClosure K) := by
  by_contra! h
  let L := IntermediateField.adjoin K {(z : AlgebraicClosure K)}
  let _ : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := K) (z : AlgebraicClosure K))
  let _ : NumberField L := NumberField.of_module_finite K L
  let x : L := ⟨z, IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
  have hx : x ≠ 0 := fun he => z.ne_zero (congrArg Subtype.val he)
  obtain ⟨k, hk, he⟩ :=
    finite_order_of_bounded_places (E := AlgebraicClosure K) hx (fun ν => h ν)
  apply hnt
  refine ⟨k, hk, Units.ext ?_⟩
  have hpow := congrArg (algebraMap L (AlgebraicClosure K)) he
  rw [map_pow, map_one] at hpow
  exact hpow

end Schinzel
