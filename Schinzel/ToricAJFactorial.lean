module

public import Schinzel.IntermediateStandardAJ

@[expose] public section

/-!
# A common ramification index for all branches

Suppose some simultaneous power substitution splits a monic polynomial.
One can replace the index by any common multiple of 1 through the
degree. Indeed, the size of the orbit of each root divides such a
multiple. The exponent comparison used for a single sheet therefore
applies to every root at once.
-/

namespace Schinzel.Toric
open MvPowerSeries

variable {σ L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    {p : Polynomial (MvPowerSeries σ L)} {m j : ℕ}

theorem splits_of_common_multiple (hp : p.Monic) (hm : m ≠ 0)
    (hs : (p.map (expand m hm).toRingHom).Splits) (hj : j ≠ 0)
    (hd : ∀ i, 0 < i → i ≤ p.natDegree → i ∣ j) :
    (p.map (expand j hj).toRingHom).Splits := by
  let _ : IsDomain (MvPowerSeries σ L) := NoZeroDivisors.to_isDomain _
  let _ : NeZero m := ⟨hm⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L m
  let e := (expand (σ := σ) (R := L) m hm).toRingHom
  let t := (expand (σ := σ) (R := L) j hj).toRingHom
  have hi : Function.Injective e := FormalSheet.expand_injective hm
  have ht : Function.Injective t := FormalSheet.expand_injective hj
  have he : (p.map t).map e = (p.map e).map t := by
    rw [Polynomial.map_map,Polynomial.map_map,FormalSheet.expand_comm hm hj]
  apply Polynomial.Splits.of_splits_map_of_injective hi
  · rw [he]
    exact hs.map t
  intro y hy
  rw [he,hs.roots_map_of_injective ht] at hy
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
  obtain ⟨S,hS,hpos,hle⟩ := FormalSheet.exists_orbit hp.ne_zero hm
    (Polynomial.isRoot_of_mem_roots hx)
  obtain ⟨r,hr⟩ := hd _ hpos hle
  apply FormalSheet.expanded_image hm hj
  intro n hn i
  rw [hr,mul_right_comm]
  exact dvd_mul_of_dvd_left (hS.divisibility hm hζ hn i) _

/-- A factorial denominator suffices even when the first splitting
has no specified ramification bound. -/
theorem splits_factorial (hp : p.Monic) (hm : m ≠ 0)
    (hs : (p.map (expand m hm).toRingHom).Splits) :
    (p.map (expand p.natDegree.factorial (Nat.factorial_ne_zero _)).toRingHom).Splits :=
  splits_of_common_multiple hp hm hs _ fun _ => Nat.dvd_factorial

theorem ClassicalAJ.factorial (h : ClassicalAJ L)
    {q : Polynomial (MvPowerSeries (Option Unit) L)} (hq : q.Monic)
    (ho : NormalCrossings q.discr) :
    (q.map (expand q.natDegree.factorial (Nat.factorial_ne_zero _)).toRingHom).Splits := by
  obtain ⟨m,hm,hs⟩ := h q hq ho
  exact splits_factorial hq hm hs

end Schinzel.Toric
