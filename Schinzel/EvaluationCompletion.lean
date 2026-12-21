module

public import Schinzel.CoverCompletion
public import Schinzel.EvaluationBasis
public import Schinzel.EvaluationDescent

@[expose] public section

/-!
# A single completion for every splitting field

Choose the supplementary truncations in the coefficient space over K.
Only the final evaluation uses an extension. The choice is independent
of that extension and of the ordering of the roots.
-/

namespace Schinzel
open Polynomial
universe v

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι] {d : ℕ}

/-- Choose a full set of independent remainder vectors over K. -/
theorem complete_remainders (H : K[X]) (hd : H.natDegree = d) (p : ι → K[X])
    (h : LinearIndependent K (fun i (k : Fin d) => ((p i) % H).coeff k))
    (P : K[X]) (hp : P ≠ 0) (hle : d ≤ P.natDegree) :
    ∃ s : Fin (d - Fintype.card ι) → Fin d,
      LinearIndependent K (fun i (k : Fin d) =>
        (Sum.elim p (fun j => upperCut P (P.natDegree - (s j).val)) i % H).coeff k) := by
  obtain ⟨s, hs⟩ := complete_rows _ h _ (truncation_remainders H hd P hp hle)
  refine ⟨s, ?_⟩
  convert hs using 1
  funext i
  cases i <;> rfl

/-- Starting from a ground-field test on one list of roots, complete
the rows once and for all as in §4.2. -/
theorem complete_evaluations (H : K[X]) (hd : H.natDegree = d)
    (z : Fin d → L) (hz : Function.Injective z)
    (hr : ∀ j, H.eval₂ (algebraMap K L) (z j) = 0) (p : ι → K[X])
    (h : ∀ c : ι → K, (∀ j, (∑ i, algebraMap K L (c i) *
      (p i).eval₂ (algebraMap K L) (z j)) = 0) → ∀ i, c i = 0)
    (P : K[X]) (hp : P ≠ 0) (hle : d ≤ P.natDegree) :
    ∃ s : Fin (d - Fintype.card ι) → Fin d, ∀ (E : Type v) [Field E] [Algebra K E]
      (y : Fin d → E), Function.Injective y →
      (∀ j, H.eval₂ (algebraMap K E) (y j) = 0) →
      LinearIndependent E (fun i j =>
        (Sum.elim p (fun k => upperCut P (P.natDegree - (s k).val)) i).eval₂
          (algebraMap K E) (y j)) := by
  have hi := (remainder_independent_iff H hd z hz hr p).mpr h
  obtain ⟨s, hs⟩ := complete_remainders H hd p hi P hp hle
  exact ⟨s, fun _ _ _ y hy hroot => evaluation_of_remainders H hd y hy hroot _ hs⟩

omit [Algebra K L] [Fintype ι] in
theorem evaluation_reindex_det (φ : K →+* L) (p : ι → K[X]) (z : Fin d → L)
    (hi : LinearIndependent L (fun i j => (p i).eval₂ φ (z j))) (e : Fin d ≃ ι) :
    (Matrix.of fun i j => (p (e i)).eval₂ φ (z j)).det ≠ 0 := by
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_row_iff]
  exact hi.comp e e.injective

/-- The ordering and the supplementary rows can both be chosen before
passing to a second splitting field or a different embedding. -/
theorem complete_evaluation_matrix (H : K[X]) (hd : H.natDegree = d)
    (z : Fin d → L) (hz : Function.Injective z)
    (hr : ∀ j, H.eval₂ (algebraMap K L) (z j) = 0) (p : ι → K[X])
    (h : ∀ c : ι → K, (∀ j, (∑ i, algebraMap K L (c i) *
      (p i).eval₂ (algebraMap K L) (z j)) = 0) → ∀ i, c i = 0)
    (P : K[X]) (hp : P ≠ 0) (hle : d ≤ P.natDegree) :
    ∃ (s : Fin (d - Fintype.card ι) → Fin d) (e : Fin d ≃ (ι ⊕ Fin (d - Fintype.card ι))),
      ∀ (E : Type v) [Field E] (φ : K →+* E) (y : Fin d → E), Function.Injective y →
      (∀ j, H.eval₂ φ (y j) = 0) →
      (Matrix.of fun i j =>
        (Sum.elim p (fun k => upperCut P (P.natDegree - (s k).val)) (e i)).eval₂
          φ (y j)).det ≠ 0 := by
  have hi := (remainder_independent_iff H hd z hz hr p).mpr h
  have hcard : Fintype.card ι ≤ d := by simpa using hi.fintype_card_le_finrank
  obtain ⟨e⟩ := complete_card hcard
  obtain ⟨s, hs⟩ := complete_remainders H hd p hi P hp hle
  refine ⟨s, e.symm, ?_⟩
  intro E _ φ y hy hroot
  let _ := φ.toAlgebra
  exact evaluation_reindex_det φ _ y (evaluation_of_remainders H hd y hy hroot _ hs) _

end Schinzel
