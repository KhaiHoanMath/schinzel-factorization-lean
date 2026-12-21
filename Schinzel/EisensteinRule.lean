module

public import Schinzel.GenericIrreducibility
public import Schinzel.EisensteinLine

@[expose] public section

/-!
# Full-rank instances of Theorem A

For each vertex choose a prime dividing all the other coefficients,
to order exactly one at the other vertices. Any positive modulus then
works in the conclusion, even for nonprimitive directions.
-/

namespace Schinzel

variable {n : ℕ} {F : Laurent ℤ n}

def VertexEisenstein (F : Laurent ℤ n) : Prop :=
  ∀ v, Smith.Vertex F.coeff.support v → ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ F.coeff v ∧
    (∀ u ∈ F.coeff.support, u ≠ v → (p : ℤ) ∣ F.coeff u) ∧
    ∀ w, Smith.Vertex F.coeff.support w → w ≠ v → ¬ (p : ℤ)^2 ∣ F.coeff w

theorem VertexEisenstein.generic (h : VertexEisenstein F) (hn : 2 ≤ n)
    (hr : FullRank (rational F)) :
    Outside (fun a => Irreducible (spec a (rational F))) := by
  have hc : 2 ≤ F.coeff.support.card := by
    simpa only [support_rational] using hr.two_terms (by omega)
  exact ⟨collisionSet (rational F), fun _ => spec_irreducible_of_vertex_eisenstein hc h⟩

theorem theoremA_of_vertex_eisenstein (hn : 2 ≤ n) (hr : FullRank (rational F))
    (h : VertexEisenstein F) :
    Irreducible (rational F) ∧ Conclusion (rational F) ∧
      ∀ e : ℕ, 0 < e → FiniteRule (rational F) e := by
  have hi := h.generic hn hr
  exact ⟨irreducible_of_spec hi, conclusion_of_irreducible_spec hn hr hi,
    fun _ he => finite_rule_of_irreducible_spec hn hr hi he⟩

end Schinzel

