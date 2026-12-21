module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section

/-!
# Integral derivatives at the origin

The coefficient of order n is the constant term of the n-th
derivative divided by n!. If the derivatives satisfy monic equations,
their constant terms belong to the integrally closed coefficient
ring. In characteristic zero the factorial is a unit there. This
recovers the whole sheet in the original ring of series.
-/

namespace Schinzel.Toric
open Polynomial

variable {L R : Type*} [Field L] [CommRing R]

/-- Specializing a monic equation to order zero gives an integral
element of the fraction field of the univariate series ring. -/
theorem integral_constant_term
    (φ : R →+* PowerSeries (FractionRing (PowerSeries L)))
    (hc : ∀ x, ∃ t : PowerSeries L, PowerSeries.constantCoeff (φ x) = algebraMap _ _ t)
    {g : R[X]} (hg : g.Monic) {z} (hz : (g.map φ).IsRoot z) :
    ∃ t : PowerSeries L, PowerSeries.constantCoeff z = algebraMap _ _ t := by
  let i := algebraMap (PowerSeries L) (FractionRing (PowerSeries L))
  let p := (g.map φ).map PowerSeries.constantCoeff
  have hcoeff : p ∈ lifts i := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro j
    unfold p
    rw [coeff_map,coeff_map]
    obtain ⟨t,ht⟩ := hc (g.coeff j)
    exact ⟨t,ht.symm⟩
  obtain ⟨q,hq⟩ := (mem_lifts _).mp hcoeff
  have hm : q.Monic := monic_of_injective
    (IsFractionRing.injective (PowerSeries L) (FractionRing (PowerSeries L)))
    (by rw [show algebraMap (PowerSeries L) _ = i from rfl,hq]; exact (hg.map _).map _)
  have hi : IsIntegral (PowerSeries L) (PowerSeries.constantCoeff z) := by
    refine ⟨q,hm,?_⟩
    rw [← eval_map,show algebraMap (PowerSeries L) _ = i from rfl,hq]
    unfold p
    rw [eval_map_apply,show (g.map φ).eval z = 0 from hz,map_zero]
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨t,ht.symm⟩

variable [CharZero L]

theorem integral_coefficient_of_derivative
    (φ : R →+* PowerSeries (FractionRing (PowerSeries L)))
    (hc : ∀ x, ∃ t : PowerSeries L, PowerSeries.constantCoeff (φ x) = algebraMap _ _ t)
    (y : PowerSeries (FractionRing (PowerSeries L))) (n : ℕ)
    {g : R[X]} (hg : g.Monic) (hz : (g.map φ).IsRoot ((PowerSeries.derivative^[n]) y)) :
    ∃ t : PowerSeries L, PowerSeries.coeff n y = algebraMap _ _ t := by
  obtain ⟨t,he⟩ := integral_constant_term φ hc hg hz
  rw [PowerSeries.constantCoeff_iterate_derivative] at he
  have hu : IsUnit ((Nat.factorial n) : PowerSeries L) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,map_natCast,isUnit_iff_ne_zero]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  obtain ⟨u,hu⟩ := hu.exists_left_inv
  refine ⟨u*t,?_⟩
  rw [map_mul,← he,← mul_assoc,← map_natCast (algebraMap (PowerSeries L) _),
    ← map_mul,hu,map_one,one_mul]

theorem splits_of_integral_derivatives [IsDomain R] {p : R[X]}
    (φ : R →+* PowerSeries (FractionRing (PowerSeries L))) (hi : Function.Injective φ)
    (hc : ∀ x, ∃ t : PowerSeries L, PowerSeries.constantCoeff (φ x) = algebraMap _ _ t)
    (hr : ∀ y, (∀ n, ∃ t : PowerSeries L, PowerSeries.coeff n y = algebraMap _ _ t) →
      ∃ x, φ x = y)
    (hs : (p.map φ).Splits)
    (hd : ∀ y, (p.map φ).IsRoot y → ∀ n : ℕ, ∃ g : R[X],
      g.Monic ∧ (g.map φ).IsRoot ((PowerSeries.derivative^[n]) y)) : p.Splits := by
  apply hs.of_splits_map_of_injective hi
  intro y hy
  apply hr
  intro n
  obtain ⟨g,hg,hz⟩ := hd y (isRoot_of_mem_roots hy) n
  exact integral_coefficient_of_derivative φ hc y n hg hz

end Schinzel.Toric
