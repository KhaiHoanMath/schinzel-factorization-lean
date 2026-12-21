module

public import Schinzel.ToricPuiseuxLift
public import Schinzel.ToricPuiseux

@[expose] public section

/-!
# Embedding finite Laurent series extensions

The embedding restricts to the power substitution on the original
parameter. In particular the coefficient field is fixed.
-/

namespace Schinzel.Toric

theorem puiseux_embed {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    (E : Type*) [Field E] [Algebra (FractionRing (PowerSeries L)) E]
    [FiniteDimensional (FractionRing (PowerSeries L)) E] :
    ∃ m : ℕ, ∃ hm : m ≠ 0, ∃ φ : E →+* FractionRing (PowerSeries L),
      ∀ t : PowerSeries L, φ (algebraMap (FractionRing (PowerSeries L)) E
        (algebraMap _ (FractionRing (PowerSeries L)) t)) =
        algebraMap _ (FractionRing (PowerSeries L)) (PowerSeries.expand m hm t) :=
  puiseux_embed_of_split E puiseux_split

end Schinzel.Toric
