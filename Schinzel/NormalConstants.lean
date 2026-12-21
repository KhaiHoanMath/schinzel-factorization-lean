module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

/-!
# Finite Galois fields of constants

Taking the normal closure of a simple extension places a prescribed
algebraic constant in a finite Galois subfield of the given closure.
-/

namespace Schinzel

universe u
variable {K : Type u} [Field K]

theorem exists_normal_constant [NumberField K] (y : AlgebraicClosure K) :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K L ∧ IsGalois K L ∧ y ∈ L := by
  let E := IntermediateField.adjoin K {y}
  let _ : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral y)
  exact ⟨IntermediateField.normalClosure K E (AlgebraicClosure K),
    inferInstance, inferInstance, E.le_normalClosure (IntermediateField.mem_adjoin_simple_self K y)⟩

theorem constants_fieldRange (L : IntermediateField K (AlgebraicClosure K)) :
    (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange = L :=
  L.fieldRange_val

end Schinzel
