module

public import Schinzel.GeometricLines
public import Schinzel.ScalarCore
public import Mathlib.FieldTheory.Normal.Closure

@[expose] public section

/-!
# Passing to a Galois coefficient field

The normal closure of the number field lies in the given algebraic
closure. A change of coefficients inside this closure preserves geometric
irreducibility, including after pullback. For a specialization the core
commutes with scalar extension up to a unit, so irreducibility descends
to the original field in every direction.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra

universe u
variable {K : Type u} [Field K] {n : ℕ} {J : Laurent K n}

/-- Descent of irreducibility after removing the torsion factors. -/
theorem irreducible_core_of_base_change {L : Type*} [Field L] (φ : K →+* L)
    (a : Vec n) (P : Laurent K n)
    (hi : Irreducible (core (spec a (mapRingHom (Vec n) φ P)))) :
    Irreducible (core (spec a P)) := by
  rw [← map_spec_coeff] at hi
  have hf := (map_core_associated φ (spec a P)).symm.irreducible hi
  refine ⟨fun hu => hf.not_isUnit (hu.map _), ?_⟩
  intro A B he
  rw [he, map_mul] at hf
  exact (hf.isUnit_or_isUnit rfl).imp (map_coeff_isUnit_iff φ A).mp
    (map_coeff_isUnit_iff φ B).mp

/-- Check geometric irreducibility before and after a field extension
inside the same algebraic closure. -/
theorem geometric_base_change_iff (L : Type*) [Field L] [Algebra K L]
    [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)]
    [Algebra.IsAlgebraic L (AlgebraicClosure K)] (P : Laurent K n) :
    Irreducible (geometric (mapRingHom (Vec n) (algebraMap K L) P)) ↔
      Irreducible (geometric P) := by
  rw [irreducible_geometric_iff_map_closure (AlgebraicClosure K)]
  have he : mapRingHom (Vec n) (algebraMap L (AlgebraicClosure K))
      (mapRingHom (Vec n) (algebraMap K L) P) = geometric P := by
    ext v
    rw [coeff_mapRingHom, coeff_mapRingHom, geometric_coeff,
      IsScalarTower.algebraMap_apply K L (AlgebraicClosure K)]
  rw [he]

/-- One Galois extension of the coefficient field suffices for all
directions and all pullbacks of the equation. -/
theorem galois_equation [NumberField K] (hi : Irreducible (geometric J)) (hr : FullRank J) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (g : Laurent L n),
      Irreducible (geometric g) ∧ FullRank g ∧
      (∀ a, StableAlong (geometric J) a → StableAlong (geometric g) a) ∧
      Outside (fun a => Irreducible (core (spec a g)) → Irreducible (core (spec a J))) := by
  let _ := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let _ : IsAlgClosure ℚ (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  let g := mapRingHom (Vec n) (algebraMap K L) J
  have hs : g.coeff.support = J.coeff.support := by
    ext v
    unfold g
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, coeff_mapRingHom]
    exact map_ne_zero_iff _ (algebraMap K L).injective
  refine ⟨L, inferInstance, inferInstance, inferInstance, g,
    (geometric_base_change_iff L J).mpr hi, ?_, ?_, ?_⟩
  · unfold FullRank
    rw [hs]
    exact hr
  · intro a ha U hU hu
    unfold g
    rw [← geometric_pull, ← laurent_map_pull, geometric_base_change_iff, geometric_pull]
    exact ha U hU hu
  · exact ⟨∅, fun a _ => irreducible_core_of_base_change (algebraMap K L) a J⟩

end Schinzel
