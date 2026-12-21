module

public import Schinzel.ToricEndSplitting

@[expose] public section

/-!
# The two embeddings of the rational function field

The change of parameter y = 1/v turns an origin into a place at
infinity. The reverse polynomial expresses its leading coefficient
as a residue. This also gives the precise exponent of the denominator
in the comparison of a polynomial with its value at infinity.
-/

namespace Schinzel.Toric
open Polynomial

variable {K E : Type*} [Field K] [Field E]

private theorem inverse_eval (τ : K[X] →+* E) (ht : τ X ≠ 0) (p : K[X]) :
    τ X ^ p.natDegree * eval₂ (τ.comp C) (τ X)⁻¹ p = τ p.reverse := by
  let _ := invertibleOfNonzero (inv_ne_zero ht)
  have he := eval₂_reverse_mul_pow (τ.comp C) (τ X)⁻¹ p
  rw [invOf_eq_inv,inv_inv] at he
  have hτ : eval₂RingHom (τ.comp C) (τ X) = τ :=
    Polynomial.ringHom_ext (fun _ => by rw [coe_eval₂RingHom,eval₂_C]; rfl)
      (by rw [coe_eval₂RingHom,eval₂_X])
  rw [← coe_eval₂RingHom,hτ] at he
  rw [← he,inv_pow,mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ ht),mul_one]

theorem reciprocal_embedding (φ : FractionRing K[X] →+* E) (R : Subring E)
    (h : ∀ p : K[X], ∃ h : φ (algebraMap K[X] _ p) ∈ R,
      aeval (0 : AlgebraicClosure K) p ≠ 0 ↔ IsUnit (⟨_,h⟩ : R)) :
    ∃ ψ : FractionRing K[X] →+* E, InfinityPlace ψ R ∧
      (∀ c : K, ψ (algebraMap K[X] _ (C c)) = φ (algebraMap K[X] _ (C c))) ∧
      reciprocal ψ = φ (algebraMap K[X] _ X) := by
  let τ := φ.comp (algebraMap K[X] _)
  have hi : Function.Injective τ :=
    φ.injective.comp (IsFractionRing.injective K[X] (FractionRing K[X]))
  have ht : τ X ≠ 0 := (map_ne_zero_iff _ hi).mpr X_ne_zero
  let σ := eval₂RingHom (τ.comp C) (τ X)⁻¹
  have he (p : K[X]) : τ X ^ p.natDegree * σ p = τ p.reverse := inverse_eval τ ht p
  have hu : ∀ p : nonZeroDivisors K[X], IsUnit (σ p) := by
    intro p
    apply isUnit_iff_ne_zero.mpr
    intro hp
    have hne := (map_ne_zero_iff _ hi).mpr
      (reverse_eq_zero.not.mpr (nonZeroDivisors.ne_zero p.property))
    exact hne ((he p).symm.trans (by rw [hp,mul_zero]))
  let ψ : FractionRing K[X] →+* E := IsLocalization.lift hu
  have hψ (p : K[X]) : ψ (algebraMap K[X] _ p) = σ p := IsLocalization.lift_eq hu p
  have hX : reciprocal ψ = φ (algebraMap K[X] _ X) := by
    rw [reciprocal,hψ]
    change (eval₂ (τ.comp C) (τ X)⁻¹ X)⁻¹ = τ X
    rw [eval₂_X,inv_inv]
  refine ⟨ψ,?_,fun c => ?_,hX⟩
  · obtain ⟨hX₀,hX₁⟩ := h X
    refine ⟨hX.symm ▸ hX₀,?_,?_⟩
    · have hnu : ¬ IsUnit (⟨_,hX₀⟩ : R) := hX₁.not.mp (by simp)
      intro hx
      exact hnu ((congrArg IsUnit (Subtype.ext hX : (⟨_,_⟩ : R) = ⟨_,hX₀⟩)).mp hx)
    · intro p hp
      obtain ⟨h₀,h₁⟩ := h p.reverse
      have hz : aeval (0 : AlgebraicClosure K) p.reverse ≠ 0 := by
        rw [aeval_def,eval₂_at_zero,coeff_zero_reverse]
        exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr
          (leadingCoeff_ne_zero.mpr hp)
      rw [hX,hψ]
      change ∃ h : τ X ^ p.natDegree * σ p ∈ R, IsUnit (⟨_,h⟩ : R)
      rw [he]
      exact ⟨h₀,h₁.mp hz⟩
  · rw [hψ]
    exact eval₂_C _ _

end Schinzel.Toric
