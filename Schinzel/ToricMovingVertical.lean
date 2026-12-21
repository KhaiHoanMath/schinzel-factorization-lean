module

public import Schinzel.ToricMovingRamify
public import Schinzel.ToricTransverse
public import Schinzel.ToricInverse

@[expose] public section

/-!
# Transverse intersections from the local Abhyankar–Jung theorem

Choose a local equation H of the reduced branch locus. A simple
zero on the central fibre makes H a new longitudinal coordinate.
In that coordinate the resultant divides a power of the parameter
times a unit, so ramification in this coordinate alone supplies the
required integral splitting.
-/

namespace Schinzel.Toric

theorem VerticalAJ.crossing {K : Type*} [Field K] [CharZero K]
    (h : VerticalAJ (AlgebraicClosure K)) : CrossingSplitting K := by
  intro q P B _ _ _ _ _ hmodel A _ hk x hx he
  obtain ⟨H,h₀,h₁,m,U,hu,hd⟩ := hmodel.transverse hk hx he
  obtain ⟨η,hi,hunit,hη⟩ := transverse_inverse H x h₀ h₁
  exact h.moving (η := η) ⟨hi,hunit⟩ (hmodel.1.map _) hη hu hd

end Schinzel.Toric
