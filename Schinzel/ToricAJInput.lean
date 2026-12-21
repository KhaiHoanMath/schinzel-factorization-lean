module

public import Schinzel.IntermediateIrreducibleAJ
public import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section

/-!
# The two cases of the local Abhyankar–Jung theorem used below

A parameter which does not divide the discriminant may be left
unchanged. We use iterated series in that case, with the unramified
parameter on the outside.
-/

namespace Schinzel.Toric
open Polynomial

def VerticalAJ (L : Type*) [Field L] : Prop :=
  ∀ p : Polynomial (PowerSeries (PowerSeries L)), p.Monic →
    (∃ a : ℕ, ∃ u, IsUnit u ∧ p.resultant p.derivative = PowerSeries.C (PowerSeries.X^a) * u) →
      ∃ m : ℕ, ∃ hm : m ≠ 0, (p.map (PowerSeries.map (PowerSeries.expand m hm).toRingHom)).Splits

structure LocalAbhyankarJung (L : Type*) [Field L] : Prop where
  corner : ∀ p : Polynomial (MvPowerSeries (Option Unit) L), p.Monic →
    NormalCrossings p.discr → ∃ m : ℕ, ∃ hm : m ≠ 0,
      (p.map (MvPowerSeries.expand m hm).toRingHom).Splits
  vertical : VerticalAJ L

end Schinzel.Toric
