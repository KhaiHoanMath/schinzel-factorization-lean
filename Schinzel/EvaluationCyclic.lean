module

public import Schinzel.CyclicPlace
public import Schinzel.EvaluationNormalized

@[expose] public section

/-!
# Indexed minors for the cyclic covers

The set S of indexed roots can be prescribed independently of the
cover. We retain a subset I and only rows of the cyclic system.
The loss in the logarithmic bound is explicit.
-/

namespace Schinzel
open Polynomial NumberField Real

variable {K E : Type*} [Field K] [NumberField K] [Field E] {d : ℕ}

/-- A normalized minor involving only the original cyclic rows.
The column labels refer to the original list of roots. -/
noncomputable def indexedCoverMatrix (B n L q : ℕ) (G : Polynomial (K[X]))
    (w : InfinitePlace K) (ψ : K →+* ℂ) (z : Fin d → ℂ)
    (I : Finset (Fin d)) (u : ↥I ↪ CoverIndices d n L q) : Matrix ↥I ↥I ℂ :=
  Matrix.of fun i j : ↥I =>
    (cyclicTest (B%q) (B/q) G (u i)).eval₂ ψ (z j) / (archSum (planeSpecialize B G) w : ℂ)

namespace CyclicData

variable [Algebra K E] [Algebra.IsAlgebraic K E]
  {F G : Polynomial (K[X])} {H : K[X]} {B L n q N : ℕ} [NeZero d]
  (D : CyclicData F G H B L n d q)
include D

/-- A lower bound after deleting the supplementary rows and
all columns outside the prescribed set S. -/
theorem indexed_minor (hq : 0 < q) {a : K} (ha : a ≠ 0)
    (z : Fin d → E) (hz : Function.Injective z) (hnz : ∀ i, z i ≠ 0)
    (he : H.map (algebraMap K E) = C (algebraMap K E a) * ∏ i, (X - C (z i)))
    (hN : d ≤ N) (w : InfinitePlace K) (φ : E →+* ℂ)
    (hext : ∀ x, ‖φ (algebraMap K E x)‖ = w x) (S : Finset (Fin d)) :
    ∃ (I : Finset (Fin d)) (u : ↥I ↪ CoverIndices d n L q), I ⊆ S ∧
      n*q*coverShifts d n L q ≤ I.card + (d - S.card) ∧
      (indexedCoverMatrix B n L q G w (φ.comp (algebraMap K E)) (φ ∘ z) I u).det ≠ 0 ∧
      d * log N - (Module.finrank ℚ K : ℝ) *
        (d * log N - discriminantHeight H + 2*d*coefficientHeight (planeSpecialize B G)) -
        2 * ((d - I.card : ℕ) : ℝ) * log d ≤
          2 * log ‖(indexedCoverMatrix B n L q G w (φ.comp (algebraMap K E)) (φ ∘ z) I u).det‖ := by
  obtain ⟨k, e, hk, hdet, h⟩ := D.place hq ha z hz hnz he hN w φ hext
  let P := planeSpecialize B G
  let A := Matrix.of fun i j => (upperCut P (k i)).eval₂ (algebraMap K E) (z j)
  let p (i : CoverIndices d n L q) (j : Fin d) :=
    (cyclicTest (B%q) (B/q) G i).eval₂ (algebraMap K E) (z j)
  have hr := upperCut_root_of_dvd (algebraMap K E) D.ambient_dvd z he
  have hb (i j : Fin d) : ‖φ (A i j)‖ ≤ archSum P w :=
    upperCut_place_bound _ (hnz j) (hr j) (k i) w φ hext
  have hp (i : CoverIndices d n L q) (j : Fin d) : A (e.symm (.inl i)) j = p i j := by
    simp only [A, Matrix.of_apply, P, hk, p]
  obtain ⟨I, u, hsub, hcard, hne, hlog⟩ :=
    normalized_minor A hdet φ _ (archSum_pos D.specialized w) hb e p hp S
  rw [card_coverIndices] at hcard
  have hm : (Matrix.of fun i j : ↥I => φ (p (u i) j) / (archSum P w : ℂ)) =
      indexedCoverMatrix B n L q G w (φ.comp (algebraMap K E)) (φ ∘ z) I u := by
    ext i j
    simp only [p, P, indexedCoverMatrix, Matrix.of_apply, hom_eval₂, Function.comp_apply]
  rw [hm] at hne hlog
  refine ⟨I, u, hsub, hcard, hne, ?_⟩
  rw [mul_assoc 2 ((d - I.card : ℕ) : ℝ)]
  refine (sub_le_sub h le_rfl).trans ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left hlog (by norm_num)

end CyclicData
end Schinzel
