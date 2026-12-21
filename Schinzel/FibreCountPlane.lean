module

public import Schinzel.FibreCountResultant
public import Schinzel.FibreResultantPrimitive
public import Schinzel.CoverDegree

@[expose] public section

/-!
# Branch count under the plane hypotheses

The x-degree bound is given for the ambient equation G. It passes
to the divisor F by exchanging the variables. The first cyclic cover
is enough to control the total cost of marking exceptional branches.
-/

namespace Schinzel
open Polynomial
open scoped Classical

variable {K E ι : Type*} [Field K] [Field E] {F G : Polynomial (K[X])} {L B D : ℕ}

/-- The branch cost in Section 4.4, with an explicit constant. -/
theorem fibreLoss_plane [CharZero K] (φ : K →+* E)
    (hg : G ≠ 0) (hL : ∀ i, (G.coeff i).natDegree ≤ L)
    (hdvd : F ∣ G) (hx : ¬ C X ∣ F) (h₀ : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree)
    (hi : Irreducible (bivariateLaurent (coverPoly (B % 1) 1 F)))
    (T : Finset ι) (S : ι → Finset E) (hov : ∀ x, (T.filter fun i => x ∈ S i).card ≤ D) :
    (∑ i ∈ T, ∑ x ∈ S i,
      fibreLoss F.natDegree ((F.map (mapRingHom φ)).map (evalRingHom x))) ≤
        D * ((4*F.natDegree - 1)*L) := by
  have hirr := fibre_of_cover_one hi
  exact fibreLoss_bound_map φ hirr (fibre_laurent_primitive hirr hx h₀ hd)
    hd h₀ (innerDegree_of_dvd hg hdvd hL) T S hov

end Schinzel
