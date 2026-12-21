module

public import Schinzel.ToricAJReverse
public import Schinzel.ToricInfinityNormalization

@[expose] public section

/-!
# Splitting at infinity from the one-axis Abhyankar–Jung theorem

The upper longitudinal exponent of the derivative resultant is
attained in the central fibre. Its coefficient therefore gives a
unit in the reciprocal chart. The normalized equation satisfies the
one-axis hypothesis, with the transverse parameter unchanged.
-/

namespace Schinzel.Toric
open Polynomial
universe u

theorem splitAtInfinity_of_vertical {K : Type u} [Field K] [CharZero K]
    (h : VerticalAJ (AlgebraicClosure K)) {P : Polynomial (Polynomial (K[X]))}
    (hm : P.Monic) (hd : 2 ≤ P.natDegree)
    (hb : ∃ b : ℕ, (∀ j, ((P.resultant P.derivative).coeff j).natDegree ≤ b) ∧
      IsUnit (atReciprocal (P.resultant P.derivative) b)) : SplitAtInfinity P := by
  obtain ⟨M,Q,hQ,hQd,hz,he⟩ := infinity_normalization hm hd hb
  exact splitAtInfinity_of_normalization h hQ hQd hz he

end Schinzel.Toric
