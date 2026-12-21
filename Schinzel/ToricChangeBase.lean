module

public import Schinzel.ToricMonicPull
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-!
# The change to coordinates along and across the graph

The two polynomial variables are y and t, in that order. The original
torus variables y and z map to y and y^B(1+t). We allow Laurent powers
in both variables by passing to the fraction field.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial AddMonoidAlgebra

abbrev GraphField (K : Type*) [Field K] := FractionRing (Polynomial (K[X]))

variable {K : Type*} [Field K]

def graphCharacters {E : Type*} [Field E] (y z : E) (hy : y ≠ 0) (hz : z ≠ 0) :
    Multiplicative (Vec 2) →* E where
  toFun v := y ^ v.toAdd 0 * z ^ v.toAdd 1
  map_one' := by change y ^ (0:ℤ) * z ^ (0:ℤ) = 1; simp
  map_mul' v w := by
    change y ^ (v.toAdd 0 + w.toAdd 0) * z ^ (v.toAdd 1 + w.toAdd 1) = _
    rw [zpow_add₀ hy,zpow_add₀ hz]
    ring

theorem graph_y_ne (K : Type*) [Field K] :
    algebraMap (Polynomial (K[X])) (GraphField K) (C X) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    ((map_ne_zero_iff _ C_injective).mpr X_ne_zero)

theorem graph_z_ne (K : Type*) [Field K] (B : ℕ) :
    algebraMap (Polynomial (K[X])) (GraphField K) (C X ^ B * (1+X)) ≠ 0 := by
  rw [map_mul,map_pow]
  refine mul_ne_zero (pow_ne_zero _ (graph_y_ne K)) ?_
  apply (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
  intro h
  have ht := congrArg (eval (0:K[X])) h
  simp at ht

def graphField (K : Type*) [Field K] (B : ℕ) : Laurent K 2 →+* GraphField K :=
  liftNCRingHom ((algebraMap (Polynomial (K[X])) (GraphField K)).comp (C.comp C))
    (graphCharacters _ _ (graph_y_ne K) (graph_z_ne K B)) (fun _ _ ↦ Commute.all _ _)

theorem graphField_single (B : ℕ) (v : Vec 2) (r : K) :
    graphField K B (single v r) =
      algebraMap (Polynomial (K[X])) (GraphField K) (C (C r)) *
        (algebraMap (Polynomial (K[X])) (GraphField K) (C X) ^ v 0 *
         algebraMap (Polynomial (K[X])) (GraphField K) (C X ^ B * (1+X)) ^ v 1) := by
  rw [graphField, liftNCRingHom_single]
  rfl

end Schinzel.Toric
