module

public import Schinzel.Specialization
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

/-!
# Uniform exclusion of a finite field of constants

A finite separable extension has only finitely many intermediate fields.
To exclude all nontrivial intersections with a variable root field, it
therefore suffices to exclude one element from each nontrivial subfield.
-/

namespace Schinzel

open IntermediateField

/-- Pointwise exclusion of constants gives a single exceptional set for
trivial intersection with any fixed finite separable extension. -/
theorem outside_intersection_of_separable {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n : ℕ} (B : IntermediateField K E) [FiniteDimensional K B] [Algebra.IsSeparable K B]
    (P : Vec n → E → Prop)
    (h : ∀ y : E, y ∉ (⊥ : IntermediateField K E) →
      Outside (fun a => ∀ x, P a x → y ∉ K⟮x⟯)) :
    Outside (fun a => ∀ x, P a x → B ⊓ K⟮x⟯ = ⊥) := by
  classical
  have : Finite (IntermediateField K B) :=
    Field.finite_intermediateField_of_exists_primitive_element K B
      (Field.exists_primitive_element K B)
  let := Fintype.ofFinite (IntermediateField K B)
  -- Test each possible intersection as a subfield of B.
  let Q (A : IntermediateField K B) (a : Vec n) :=
    ∀ x, P a x → A ≤ (K⟮x⟯).comap B.val →
      ∀ y ∈ A, B.val y ∈ (⊥ : IntermediateField K E)
  have hall : ∀ A : IntermediateField K B, Outside (Q A) := by
    intro A
    by_cases hc : ∀ y ∈ A, B.val y ∈ (⊥ : IntermediateField K E)
    · exact ⟨∅, fun _ _ _ _ _ => hc⟩
    push Not at hc
    obtain ⟨y, hy, hny⟩ := hc
    exact (h (B.val y) hny).mono fun _ ha x hx hle => (ha x hx (hle hy)).elim
  refine (Outside.all (s := Finset.univ) (P := Q) (fun A _ => hall A)).mono ?_
  intro a ha x hx
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨hB, hroot⟩ := IntermediateField.mem_inf.mp hy
  exact ha ((K⟮x⟯).comap B.val) (Finset.mem_univ _) x hx le_rfl ⟨y, hB⟩ hroot

/-- For a number field, the finite extension of constants may be arbitrary. -/
theorem outside_intersection {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (B : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K B]
    (P : Vec n → AlgebraicClosure K → Prop)
    (h : ∀ y : AlgebraicClosure K, y ∉ (⊥ : IntermediateField K (AlgebraicClosure K)) →
      Outside (fun a => ∀ x, P a x →
        y ∉ IntermediateField.adjoin K ({x} : Set (AlgebraicClosure K)))) :
    Outside (fun a => ∀ x, P a x →
      B ⊓ IntermediateField.adjoin K ({x} : Set (AlgebraicClosure K)) = ⊥) :=
  outside_intersection_of_separable B P h

end Schinzel
