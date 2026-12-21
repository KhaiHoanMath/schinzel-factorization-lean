module

public import Schinzel.Specialization
public import Schinzel.TransferRelations

@[expose] public section

/-!
# Directions controlled by the size of a shortest relation

The auxiliary integer m measures the degree range m^m in the height
estimate. The condition on the relation length is cubic in m. The
radius is measured after removing the coordinate gcd. There is no
restriction on the common multiplier of the exponents.
-/

namespace Schinzel
variable {K : Type*} [Field K] {n : ℕ}

/-- A property of all directions of primitive radius at most m^m having no
relation of sup norm at most C m³, for all m ≥ C. -/
def LogRange (P : Vec n → Prop) : Prop :=
  ∃ C : ℕ, ∀ m : ℕ, C ≤ m → ∀ a : Vec n, NoShortRelation (C * m ^ 3) a →
    radius (primitivePart a) ≤ m ^ m → P a

/-- The prescribed-lattice conclusion in this range, with a single
finite family of isogenies for all m. -/
def LogFiniteRule (F : Laurent K n) (e : ℕ) : Prop :=
  ∃ s : Finset (Mat n), (∀ U ∈ s, U.det ≠ 0) ∧
    LogRange (fun a => ∃ U ∈ s, U.mulVecLin.range = lattice e a ∧ ∃ b l, Induces F a U b l)

/-- The corresponding conclusion without prescribing the lattice. -/
def LogFactorizationRule (F : Laurent K n) : Prop :=
  ∃ s : Finset (Mat n), (∀ U ∈ s, U.det ≠ 0) ∧
    LogRange (fun a => ∃ U ∈ s, ∃ b l, Induces F a U b l)

end Schinzel
