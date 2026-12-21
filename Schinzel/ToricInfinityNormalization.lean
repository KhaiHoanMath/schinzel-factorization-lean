module

public import Schinzel.ToricInfinityResultant

@[expose] public section

/-!
# Reducing the place at infinity to the origin

The normalized equation is defined over the same ground field as the
original polynomial. The root scaling is uniform in the choice of the
field into which the two rational function fields are embedded.
-/

namespace Schinzel.Toric
open Polynomial Hensel

universe u
variable {K : Type u} [Field K] [CharZero K]
    {P : Polynomial (Polynomial (K[X]))}

theorem infinity_normalization (hm : P.Monic) (hd : 2 ≤ P.natDegree)
    (h : ∃ b : ℕ, (∀ j, ((P.resultant P.derivative).coeff j).natDegree ≤ b) ∧
      IsUnit (atReciprocal (P.resultant P.derivative) b)) :
    ∃ (M : ℕ) (Q : Polynomial (Polynomial (K[X]))), Q.Monic ∧ 2 ≤ Q.natDegree ∧
      (∃ (a : ℕ) (u : MvPowerSeries (Option Unit) K), IsUnit u ∧
        localSeries (RingHom.id K) (Q.resultant Q.derivative) =
          MvPowerSeries.monomial (seriesIndex a 0) 1 * u) ∧
      ∀ (E : Type u) [Field E] (φ ψ : FractionRing K[X] →+* E),
        (∀ c : K, ψ (algebraMap K[X] _ (C c)) = φ (algebraMap K[X] _ (C c))) →
        reciprocal ψ = φ (algebraMap K[X] _ X) →
        graphPoly Q φ = (graphPoly P ψ).scaleRoots (PowerSeries.C (reciprocal ψ ^ M)) := by
  obtain ⟨b,hD,hu⟩ := h
  obtain ⟨M,hb,hM⟩ := Infinity.exists_bound hm b
  obtain ⟨hq,hdeg⟩ := Infinity.model_monic_degree hm M
  exact ⟨M,Infinity.model P M,hq,hd.trans hdeg.ge,
    Infinity.model_at_zero hm hd hM hb hD hu,fun _ _ => Infinity.model_graph hm hM⟩

end Schinzel.Toric
