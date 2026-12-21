module

public import Schinzel.ToricMovingPower
public import Schinzel.ToricAJInput

@[expose] public section

/-!
# Ramification in the longitudinal variable

Once the branch divisor has been made stationary, the local theorem
can leave the transverse parameter fixed. Its conclusion is an actual
splitting in the integral ring of the ramified chart, before any
passage to a fraction field.
-/

namespace Schinzel.Toric
open Polynomial

universe u
variable {K L : Type u} [Field K] [CharZero K] [Field L] [CharZero L]

theorem VerticalAJ.moving (h : VerticalAJ L)
    {x : AlgebraicClosure K} {η : K[X] →+* PowerSeries (PowerSeries L)}
    (hc : LocalCoordinate x η)
    {P : Polynomial (Polynomial (K[X]))} (hm : P.Monic)
    {H U : Polynomial (K[X])} {m : ℕ}
    (he : eval₂RingHom η PowerSeries.X H = PowerSeries.C PowerSeries.X)
    (hu : aeval x (U.coeff 0) ≠ 0)
    (hd : P.resultant P.derivative ∣ H^m * U) :
    ∃ (E : Type u) (_ : Field E) (T : Subring E)
      (ψ : PowerSeries (FractionRing K[X]) →+* PowerSeries E),
      MovingChart x T ψ ∧ (movingPoly P ψ).Splits ∧
      ∀ z, (movingPoly P ψ).IsRoot z → ∀ i, PowerSeries.coeff i z ∈ T := by
  obtain ⟨d,hd',hs⟩ := h _ (hm.map _) (hc.normal hm he hu hd)
  refine (hc.expansion d hd').lift_split hm ?_
  rwa [map_map,map_eval_series] at hs

end Schinzel.Toric
