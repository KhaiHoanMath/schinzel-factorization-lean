module

public import Schinzel.ToricAJDerivFraction
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

/-!
# Differentiation in the inner series variable

Differentiation on the inner series ring extends to its fraction field.
Acting coefficient by coefficient on the outer series gives the same
partial derivative on the original two-variable ring.
-/

namespace Schinzel.Toric

theorem coefficient_derivation {R : Type*} [CommRing R]
    (D : R → R) (ha : ∀ x y, D (x+y) = D x + D y)
    (hm : ∀ x y, D (x*y) = D x*y + x*D y) :
    ∃ δ : PowerSeries R → PowerSeries R, (∀ x y, δ (x+y) = δ x + δ y) ∧
      (∀ x y, δ (x*y) = δ x*y + x*δ y) ∧
      ∀ x i, PowerSeries.coeff i (δ x) = D (PowerSeries.coeff i x) := by
  let d : R →+ R := {
    toFun := D
    map_zero' := add_left_cancel (show D 0 + D 0 = D 0 + 0 by rw [← ha,zero_add,add_zero])
    map_add' := ha
  }
  let δ (x : PowerSeries R) := PowerSeries.mk (fun i => d (PowerSeries.coeff i x))
  have he (x) (i) : PowerSeries.coeff i (δ x) = d (PowerSeries.coeff i x) :=
    PowerSeries.coeff_mk _ _
  have hd (x y : R) : d (x*y) = d x*y+x*d y := hm x y
  refine ⟨δ,?_,?_,he⟩
  · intro x y
    ext i
    rw [he,map_add,map_add,map_add,he,he]
  · intro x y
    ext i
    simp only [he,PowerSeries.coeff_mul,map_add,map_sum,hd,Finset.sum_add_distrib]

theorem exists_inner_derivation (L : Type*) [Field L] :
    ∃ δ : PowerSeries (FractionRing (PowerSeries L)) → PowerSeries (FractionRing (PowerSeries L)),
      (∀ x y, δ (x+y) = δ x + δ y) ∧ (∀ x y, δ (x*y) = δ x*y + x*δ y) ∧
      ∀ (f : PowerSeries (PowerSeries L)) (i : ℕ),
        PowerSeries.coeff i (δ (PowerSeries.map (algebraMap _ _) f)) =
          algebraMap _ _ (PowerSeries.derivative (PowerSeries.coeff i f)) := by
  have hmul (x y : PowerSeries L) : PowerSeries.derivative (x*y) =
      PowerSeries.derivative x * y + x * PowerSeries.derivative y := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm y]
  obtain ⟨d,ha,hm,he⟩ := extend_derivation_fraction PowerSeries.derivative (map_add _) hmul
  obtain ⟨δ,hδa,hδm,hδ⟩ := coefficient_derivation d ha hm
  refine ⟨δ,hδa,hδm,fun f i => ?_⟩
  rw [hδ,PowerSeries.coeff_map,he]

end Schinzel.Toric
