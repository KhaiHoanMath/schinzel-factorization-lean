module

public import Schinzel.ToricAJBoth
public import Schinzel.ToricAJCommon
public import Schinzel.ToricAJFraction
public import Schinzel.ToricAbhyankar

@[expose] public section

/-!
# The two-variable Abhyankar–Jung theorem

First split the equation over each of the two rings of iterated
series with Laurent series coefficients. A common power substitution
suffices. The discriminant is still a monomial times a unit. This
allows descent of all derivatives of every root to integral elements,
and hence of the roots themselves to the formal power series ring.
-/

namespace Schinzel
open Polynomial Toric

variable {K : Type*} [Field K] {n : ℕ}

/-- Simultaneous ramification gives a splitting over the original
two-variable power series ring. -/
theorem Toric.abhyankar_jung (L : Type*) [Field L] [CharZero L] [IsAlgClosed L] :
    ClassicalAJ L := by
  let _ : IsDomain (Axes.Germ L) := NoZeroDivisors.to_isDomain _
  intro p hp ho
  rcases p.natDegree.eq_zero_or_pos with hz|hd
  · refine ⟨1,one_ne_zero,?_⟩
    rw [eq_C_of_natDegree_eq_zero hz,map_C]
    exact Splits.C _
  obtain ⟨m,hm,hs,ht⟩ := Axes.common_ramification
    (fun q hq _ => puiseux_split_two_monic q hq) p hp (Axes.crossing_ne_zero ho)
  refine ⟨m,hm,Axes.splits_of_two_axes (hp.map _) ?_ ?_ hs ht⟩
  · rwa [hp.natDegree_map]
  · rw [monic_discr_map hp]
    exact ho.expand hm

/-- The surface estimate along the entire tower of rational
function fields in characteristic zero. -/
theorem surfaceBounds [CharZero K] : SurfaceBounds K n :=
  surfaceBounds_of_abhyankar_jung abhyankar_jung

open Witt.LineAtlas

/-- The two inputs discharged by the ABC proof export are the
only external hypotheses of this reduction. -/
theorem theoremA_of_witt [NumberField K]
    (P : ∀ (L : Type) [Field L] [NumberField L], RangePredicate L)
    (hP : ∀ (L : Type) [Field L] [NumberField L], RangeTop (P L))
    (hW : ∀ (L : Type) [Field L] [NumberField L], AffineTheorem (P L)) :
    TheoremA K n :=
  theoremA_of_witt_surfaces P hP hW surfaceBounds

end Schinzel
