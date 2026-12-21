module

public import Schinzel.ToricHodge

@[expose] public section

/-!
# An obstruction to splitting over a graph

A proposed splitting has to give intersection numbers on a resolution.
Only the span of the ample class, the graph, one part of its preimage
and the exceptional classes is relevant. We record the pairing on this
finite-dimensional rational space and the local upper bound separately.
-/

namespace Schinzel.Toric

/-- Numerical data of a decomposition of the inverse image of the graph.
The parameter k is the degree of the part missing the chosen local sheet.
The last inequality is the sum of the local resultant bounds. -/
def GraphPairing (B d N : ℕ) : Prop :=
  ∃ (m k : ℕ) (H L P : Fin m → ℚ) (E : Fin B → Fin m → ℚ)
    (b : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) →ₗ[ℚ] ℚ),
    1 ≤ k ∧ k < d ∧
    (∀ x y, b x y = b y x) ∧ (∀ x, b x H = 0 → b x x ≤ 0) ∧
    b L L = 0 ∧ b L H ≠ 0 ∧ b P L = 0 ∧ (∀ i, b (E i) L = 0) ∧
    (∀ i j, b (E i) (E j) = if i = j then -((d*(d-1) : ℕ) : ℚ) else 0) ∧
    (∀ i, b (E i) P = -(k:ℚ)) ∧ -2*b P P ≤ N

theorem GraphPairing.bound {B d N : ℕ} (h : GraphPairing B d N) :
    2*B ≤ d*(d-1)*N := by
  obtain ⟨m,k,H,L,P,E,b,hk,hkd,hs,hi,hl,hh,hp,he,hee,hep,hb⟩ := h
  let a := d*(d-1)
  have hd : 0 < a := Nat.mul_pos (by omega) (by omega)
  have ha : 0 < (a : ℚ) := by exact_mod_cast hd
  have hlow := exceptional_bound hs hi hl hh hp E he ha hee hep
  have h₀ : (1:ℚ) ≤ (k:ℚ)^2 := one_le_pow₀ (by exact_mod_cast hk)
  have h₁ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℚ) B)
  have h₂ := mul_le_mul_of_nonneg_left hb ha.le
  have h₃ : 2*(B:ℚ) ≤ (a:ℚ)*N := by linarith
  exact_mod_cast h₃

end Schinzel.Toric
