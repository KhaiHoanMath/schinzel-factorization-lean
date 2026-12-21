module

public import Schinzel.ToricEndSplitting

@[expose] public section

/-!
# Integral roots after a splitting

A splitting in a ring of series controls every root after passage
to a field of coefficients. This uses only the product factorization
and the absence of zero divisors in the target series ring.
-/

namespace Schinzel.Toric
open Polynomial

theorem integral_roots_of_split {R E : Type*} [CommRing R] [IsDomain R] [Field E]
    (φ : R →+* E) {p : (PowerSeries R)[X]} (hm : p.Monic) (hs : p.Splits)
    {x : PowerSeries E} (hx : (p.map (PowerSeries.map φ)).IsRoot x) (i : ℕ) :
    PowerSeries.coeff i x ∈ φ.range := by
  have hn := (hm.map (PowerSeries.map φ)).ne_zero
  have hh := (mem_roots hn).mpr hx
  rw [hs.roots_map_of_ne_zero hn,Multiset.mem_map] at hh
  obtain ⟨y,_,rfl⟩ := hh
  rw [PowerSeries.coeff_map]
  exact RingHom.mem_range_self _ _

end Schinzel.Toric
