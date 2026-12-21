module

public import Schinzel.DiscriminantHeight
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

/-!
# Finite Gauss norms and the coefficient ideal

The finite tuple extends one term past the degree. This includes zero
even when the polynomial is dense, so its range agrees exactly with
the range of the full coefficient function.
-/

namespace Schinzel
open Polynomial NumberField Real

variable {K : Type*} [Field K] [NumberField K]

theorem gauss_content {P : (𝓞 K)[X]} (hp : P ≠ 0) :
    (∑ᶠ v : FinitePlace K, log (gauss v (P.map (algebraMap (𝓞 K) K)))) =
      -log ((Ideal.span (Set.range P.coeff)).absNorm : ℝ) := by
  let x := fun i : Fin (P.natDegree + 2) => P.coeff i.val
  have hx : x ≠ 0 :=
    Function.ne_iff.mpr ⟨⟨P.natDegree, by omega⟩, leadingCoeff_ne_zero.mpr hp⟩
  have hr : Set.range x = Set.range P.coeff := by
    ext c
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases h : i ≤ P.natDegree
      · exact ⟨⟨i, by omega⟩, rfl⟩
      refine ⟨⟨P.natDegree+1, by omega⟩, ?_⟩
      exact (coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)).trans
        (coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)).symm
  let f := P.map (algebraMap (𝓞 K) K)
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr hp
  have hg (v : FinitePlace K) : (⨆ i, v (x i)) = gauss v f := by
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      have h := le_gauss v f i.val
      rw [show f = _ from rfl, coeff_map] at h
      exact h
    · refine gauss_le_of_forall v f fun i => ?_
      obtain ⟨j, hj⟩ := hr.symm ▸ (show P.coeff i ∈ Set.range P.coeff from ⟨i, rfl⟩)
      rw [show f = _ from rfl, coeff_map, ← hj]
      exact Finite.le_ciSup_of_le j le_rfl
  have h := absNorm_mul_finprod_finitePlace_eq_one hx
  simp_rw [hr, hg] at h
  rw [← log_finprod (fun v => gauss_pos v hf), ← inv_eq_of_mul_eq_one_right h, log_inv]

end Schinzel
