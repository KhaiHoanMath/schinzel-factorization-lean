module

public import Schinzel.IntermediateBranchScale
public import Schinzel.IntermediateBoundedSheet
public import Schinzel.ToricCornerPower

@[expose] public section

/-!
# Reduction of the corner condition to a local Abhyankar–Jung input

The separable monic polynomial has coefficients in K[y,z]. The
derivative resultant is nonzero with totally ordered support. This is
a special case of normal crossings at the origin. We ask only for one
formal branch after a power substitution, without a bound on the power.
-/

namespace Schinzel.Toric
open Polynomial

variable {K : Type*} [Field K]

def AbhyankarJung (K : Type*) [Field K] : Prop :=
  ∀ P : Polynomial (Polynomial (K[X])), P.Monic → 2 ≤ P.natDegree →
    Ordered (branch (P.map cornerBase)) → branch (P.map cornerBase) ≠ 0 →
      HasRamifiedSheet (algebraMap K (AlgebraicClosure K)) P

theorem cornerRoots_of_abhyankar [CharZero K] (h : AbhyankarJung K) : CornerRoots K := by
  intro q hm hd ho hn
  obtain ⟨P,hP⟩ := exists_ordinaryModel hm
  obtain ⟨ho',hn'⟩ := hP.ordered ho hn
  obtain ⟨j,hj,hj',hx⟩ := exists_small_formal_root _ hP.1
    (h P hP.1 (hP.natDegree.symm ▸ hd) ho' hn')
  exact ⟨j,hj,hj'.trans hP.natDegree.le,_,hP.power j,hx⟩

end Schinzel.Toric
