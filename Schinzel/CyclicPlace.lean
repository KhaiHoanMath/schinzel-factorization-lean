module

public import Schinzel.CyclicSystem
public import Schinzel.OnePlaceTruncation
public import Schinzel.CoverHeight

@[expose] public section

/-!
# The cyclic determinant at a fixed infinite place

The cuts are defined over K. In particular neither the choice of place
nor the embedding of the field containing the roots enters their
construction. The constant in the lower bound uses only [K : ℚ].
-/

namespace Schinzel.CyclicData
open Polynomial NumberField Real

variable {K E : Type*} [Field K] [NumberField K] [Field E]
  [Algebra K E] [Algebra.IsAlgebraic K E]
  {F G : Polynomial (K[X])} {H : K[X]} {B L n d q N : ℕ} [NeZero d]
  (D : CyclicData F G H B L n d q)
include D

/-- A single set of cuts works simultaneously at all places. -/
theorem all_places (hq : 0 < q) {a : K} (ha : a ≠ 0)
    (z : Fin d → E) (hz : Function.Injective z) (hnz : ∀ i, z i ≠ 0)
    (he : H.map (algebraMap K E) = C (algebraMap K E a) * ∏ i, (X - C (z i)))
    (hN : d ≤ N) :
    ∃ (k : Fin d → ℕ) (e : Fin d ≃ CoverIndices d n L q ⊕ Supplement d n L q),
      (∀ i, upperCut (planeSpecialize B G) (k (e.symm (.inl i))) =
        cyclicTest (B%q) (B/q) G i) ∧
      (Matrix.of fun i j => (upperCut (planeSpecialize B G) (k i)).eval₂
        (algebraMap K E) (z j)).det ≠ 0 ∧
      ∀ (w : InfinitePlace K) (φ : E →+* ℂ), (∀ x, ‖φ (algebraMap K E x)‖ = w x) →
      d * log N - (Module.finrank ℚ K : ℝ) *
        (d * log N - discriminantHeight H + 2*d*coefficientHeight (planeSpecialize B G)) ≤
          2 * log (‖φ (Matrix.of fun i j => (upperCut (planeSpecialize B G) (k i)).eval₂
            (algebraMap K E) (z j)).det‖ / archSum (planeSpecialize B G) w ^ d) := by
  have hr (i : Fin d) : H.eval₂ (algebraMap K E) (z i) = 0 := by
    rw [← eval_map]
    exact upperCut_root_of_dvd (algebraMap K E) (dvd_refl H) z he i
  obtain ⟨k, e, hk, _, h⟩ := D.matrix hq z hz hnz hr
  have hdet := h E (algebraMap K E) z hz hr
  exact ⟨k, e, hk, hdet, one_place_upperCut D.specialized D.ambient_dvd ha z hnz he k hdet hN⟩

/-- The place in §4.3 may be prescribed independently of q. -/
theorem place (hq : 0 < q) {a : K} (ha : a ≠ 0)
    (z : Fin d → E) (hz : Function.Injective z) (hnz : ∀ i, z i ≠ 0)
    (he : H.map (algebraMap K E) = C (algebraMap K E a) * ∏ i, (X - C (z i)))
    (hN : d ≤ N) (w : InfinitePlace K) (φ : E →+* ℂ)
    (hext : ∀ x, ‖φ (algebraMap K E x)‖ = w x) :
    ∃ (k : Fin d → ℕ) (e : Fin d ≃ CoverIndices d n L q ⊕ Supplement d n L q),
      (∀ i, upperCut (planeSpecialize B G) (k (e.symm (.inl i))) =
        cyclicTest (B%q) (B/q) G i) ∧
      (Matrix.of fun i j => (upperCut (planeSpecialize B G) (k i)).eval₂
        (algebraMap K E) (z j)).det ≠ 0 ∧
      d * log N - (Module.finrank ℚ K : ℝ) *
        (d * log N - discriminantHeight H + 2*d*coefficientHeight (planeSpecialize B G)) ≤
          2 * log (‖φ (Matrix.of fun i j => (upperCut (planeSpecialize B G) (k i)).eval₂
            (algebraMap K E) (z j)).det‖ / archSum (planeSpecialize B G) w ^ d) := by
  obtain ⟨k, e, hk, hdet, h⟩ := D.all_places hq ha z hz hnz he hN
  exact ⟨k, e, hk, hdet, h w φ hext⟩

end Schinzel.CyclicData
