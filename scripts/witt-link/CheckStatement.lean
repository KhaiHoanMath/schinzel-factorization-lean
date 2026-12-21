import LinkedWitt

/-!
# Statement check for Theorem A

This file is compiled as a client of the linked module. No additional
theorem hypotheses can be supplied by the checking script. The second
example spells out the order of the choices and both conclusions.
-/

open Schinzel

universe u

example : ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ), Schinzel.TheoremA K n :=
  Schinzel.theoremA

example {K : Type u} [Field K] [NumberField K] {n : ℕ} (F : Laurent K n)
    (hi : Irreducible F) (ht : ∀ v : Vec n, v ≠ 0 → ¬ F ∣ AddMonoidAlgebra.single v 1 - 1) :
    (∃ s : Finset (Mat n), (∀ U ∈ s, U.det ≠ 0) ∧
      ∃ N : ℕ, ∀ a : Vec n,
        (∀ v : Vec n, v ≠ 0 → (∀ i, (v i).natAbs ≤ N) → dotProduct v a ≠ 0) →
        ∃ U ∈ s, ∃ b l, Induces F a U b l) ∧
    (2 ≤ n → ∀ hr : FullRank F, ∃ s : Finset (Mat n), (∀ U ∈ s, U.det ≠ 0) ∧
      ∃ N : ℕ, ∀ a : Vec n,
        (∀ v : Vec n, v ≠ 0 → (∀ i, (v i).natAbs ≤ N) → dotProduct v a ≠ 0) →
        ∃ U ∈ s, U.mulVecLin.range =
          Submodule.span ℤ {a} ⊔ multiples n (modulus hr) ∧ ∃ b l, Induces F a U b l) :=
  Schinzel.theoremA K n F hi ht

#check @Schinzel.theoremA
#check @Schinzel.schinzel_factorization
#check @Schinzel.stable_line_irreducibility
#print axioms Schinzel.theoremA
#print axioms Schinzel.schinzel_factorization
#print axioms Schinzel.stable_line_irreducibility
