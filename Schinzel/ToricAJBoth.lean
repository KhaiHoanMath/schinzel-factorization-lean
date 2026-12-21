module

public import Schinzel.ToricAJIntegral
public import Schinzel.ToricAJIntegralRoots
public import Schinzel.ToricAJIntersection
public import Schinzel.ToricAJCompatible

@[expose] public section

/-!
# Descent from the two axes

A root in the first expansion has derivatives of every order in its
series ring. Test the same derivative formulas on the roots in the
opposite expansion. The discriminant is a normal crossing, so both
tests together suffice to divide the coefficients of the norm by the
required powers of the discriminant. The derivatives are therefore
integral over the original ring. Their values on the axis recover all
coefficients of the root in the original ring.
-/

namespace Schinzel.Toric.Axes
open Polynomial

theorem splits_of_two_axes {L : Type*} [Field L] [CharZero L] {p : Polynomial (Germ L)}
    (hp : p.Monic) (hd : 0 < p.natDegree) (ho : NormalCrossings p.discr)
    (hs : (p.map (along (first L))).Splits) (ht : (p.map (along (second L))).Splits) :
    p.Splits := by
  let _ : IsDomain (Germ L) := NoZeroDivisors.to_isDomain _
  let _ := charZero_of_injective_algebraMap
    (show Function.Injective (algebraMap L (Germ L)) from MvPowerSeries.C_injective)
  obtain ⟨D,ε,hc,ha',hm',hc'⟩ := compatible L
  have ha (x y : Local L) :
      PowerSeries.derivative (x+y) = PowerSeries.derivative x + PowerSeries.derivative y :=
    map_add _ _ _
  have hm (x y : Local L) :
      PowerSeries.derivative (x*y) = PowerSeries.derivative x*y + x*PowerSeries.derivative y := by
    rw [PowerSeries.derivative.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  refine splits_of_integral_derivatives _ (along_inj (first L)) (along_constant _)
    (along_range _) hs ?_
  intro y hy n
  exact derivative_integral_of_descent hp hd (crossing_ne_zero ho) (along_inj _)
    hs ht D PowerSeries.derivative ε ha hm hc ha' hm' hc' (intersection ho) hy n

end Schinzel.Toric.Axes
