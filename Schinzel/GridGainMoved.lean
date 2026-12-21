module

public import Schinzel.GridGainCompleted

@[expose] public section

/-!
# Moving the original points and keeping the completion fixed

The rounded power sums include the additional regular-grid points.
They have equal values at frequency zero on all sheets. In the dual
estimate the additional points cancel exactly, so the perturbation
can be stated entirely in terms of the retained original points.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Real Matrix

variable {B n q m : ℕ} [NeZero B] [NeZero q] [NeZero m]
  {ι σ : Type*} [Fintype ι] [Fintype σ] {s : ι → σ} {p : ι → ℂ}

def movedPoint (C : SheetCompletion m s p) (y : ι → ℂ) (t : σ) (k : Fin m) : ℂ :=
  Sum.elim y (fun j => gridNode (C.grid j).2) (C.order (t,k))

theorem norm_movedPoint (C : SheetCompletion m s p) (y : ι → ℂ) (hy : ∀ i, ‖y i‖ = 1)
    (t : σ) (k : Fin m) : ‖movedPoint C y t k‖ = 1 := by
  unfold movedPoint
  cases C.order (t,k) <;> simp [hy, norm_gridNode]

/-- Signed power sums of the moved and added points on one sheet. -/
def movedSamples (B : ℕ) (C : SheetCompletion m s p) (e : Fin n × ZMod q ≃ σ)
    (y : ι → ℂ) (i : Fin n) (r : ZMod q) (j : ZMod B) : ℂ :=
  ∑ k, movedPoint C y (e (i,r)) k ^ j.valMinAbs

omit [NeZero B] [NeZero q] in
theorem movedSamples_zero (C : SheetCompletion m s p) (e : Fin n × ZMod q ≃ σ)
    (y : ι → ℂ) (i : Fin n) (r : ZMod q) :
    movedSamples B C e y i r 0 = m := by
  simp [movedSamples]

variable [DecidableEq σ]

theorem completion_sum (C : SheetCompletion m s p) (t : σ) (F : ι ⊕ Fin C.gaps → ℂ) :
    (∑ k, F (C.order (t,k))) =
      (∑ i ∈ univ.filter (fun i => s i = t), F (.inl i)) +
      ∑ j ∈ univ.filter (fun j => (C.grid j).1 = t), F (.inr j) := by
  let w := Sum.elim s (fun j => (C.grid j).1)
  let d (a : ι ⊕ Fin C.gaps) := if w a = t then F a else 0
  have h : (∑ a, d a) = ∑ k, F (C.order (t,k)) := by
    rw [← C.order.sum_comp d, Fintype.sum_prod_type, sum_eq_single t]
    · simp only [d, w, C.labels, ↓reduceIte]
    · intro b _ hbt
      simp only [d, w, C.labels, hbt, ↓reduceIte, sum_const_zero]
    · simp
  rw [← h, Fintype.sum_sum_type, sum_filter, sum_filter]
  rfl

private theorem moved_difference (C : SheetCompletion m s p) (y : ι → ℂ)
    (t : σ) (j : ℕ) :
    (∑ k, movedPoint C y t k ^ j) - (∑ k, fold (C.points t k) ^ j) =
      ∑ a ∈ univ.filter (fun a => s a = t), (y a ^ j - fold (p a) ^ j) := by
  let z (v : ι → ℂ) := Sum.elim v (fun k => gridNode (C.grid k).2)
  rw [← sum_sub_distrib]
  have h := completion_sum C t (fun a => z y a ^ j - fold (z p a) ^ j)
  simp only [z, Sum.elim_inl, Sum.elim_inr] at h
  have hz (k : Fin m) : fold (gridNode k) = gridNode k := by simp [fold, scale, norm_gridNode]
  simp only [hz, sub_self, sum_const_zero, add_zero] at h
  exact h

/-- The bound from a dual estimate for each set of original points.
The rounding map y is prescribed before the auxiliary grid points. -/
theorem sheetGain_moved (C : SheetCompletion m s p) (e : Fin n × ZMod q ≃ σ)
    (hq : q ≤ B) {L : ℝ} (hdet : L ≤ ∑ t, 2 * log ‖(vandermonde (C.points t)).det‖)
    (y : ι → ℂ) (hy : ∀ a, ‖y a‖ = 1) (E : Fin n → ZMod q → ℝ)
    (he : ∀ i r, 0 ≤ E i r)
    (hd : ∀ i r, ∀ a : ℕ → ℂ,
      ‖∑ j ∈ Icc 1 (2*B/q), a j * ∑ b ∈ univ.filter (fun b => s b = e (i,r)),
        (y b ^ j - fold (p b) ^ j)‖^2 ≤
        E i r * ∑ j ∈ Icc 1 (2*B/q), (j : ℝ) * ‖a j‖^2) :
    sheetGain (movedSamples B C e y) ≤ 4 *
      (completedCost n q m ((B : ℝ)/q) L (∑ i, log (scale (p i))) + ∑ i, ∑ r, E i r) := by
  refine sheetGain_completed C e hq hdet _
    (fun i r j => ∑ k, movedPoint C y (e (i,r)) k ^ j) E ?_ he ?_
  · exact fun i r => matches_circle_powers _ (norm_movedPoint C y hy _)
  · intro i r a
    simp only [foldedMoment, moved_difference]
    exact hd i r a

end Schinzel.Grid
