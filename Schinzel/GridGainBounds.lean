module

public import Schinzel.GridGainCounts
public import Schinzel.GridGainMotion
public import Schinzel.GridSheetDegree

@[expose] public section

/-!
# Completed sheets in the grid degree estimate

A separate completion may be chosen for each cover. Each gives its
own equal-mass samples. The discrepancy of the label counts is needed
only on the original curve, where the cover has degree one.
-/

namespace Schinzel.Grid
open Finset Real Matrix

variable {B n q m R Q : ℕ} [NeZero B] [NeZero q] [NeZero m]
  {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
  {s : ι → σ} {p : ι → ℂ} {d E Δ : ℝ}

def SheetEstimate (I : Fin n → Finset (ZMod B)) (d E Δ : ℝ) (q : ℕ) [NeZero q] : Prop :=
  (q = 1 → discrepancy I d ≤ E) ∧
  ∃ z : Fin n → ZMod q → ZMod B → ℂ,
    (∀ i, ∃ m, ∀ h, z i h 0 = m) ∧ sheetLoss I z ≤ B * E ∧ sheetGain z ≤ Δ

theorem estimate_of_completion [NeZero n] (C : SheetCompletion m s p)
    (e : Fin n × ZMod q ≃ σ) (I : Fin n → Finset (ZMod B))
    (g : ι → ZMod B) (x : ι → ℝ)
    (hq : q ≤ B) (hsize : m*q ≤ R*B)
    (hinj : ∀ i r, Set.InjOn g (univ.filter fun a => s a = e (i,r)))
    (hin : ∀ i r a, s a = e (i,r) → g a ∈ gridSheet (I i) r)
    {L : ℝ} (hdet : L ≤ ∑ t, 2 * log ‖(vandermonde (C.points t)).det‖)
    {c : ℝ} (hR : 0 < R) (hr : 1 + 2*c ≤ R)
    (h : ∀ a, (B : ℝ) / q * |x a - gridTurn (g a)| ≤ c)
    (hshort : ∀ a, |x a - gridTurn (g a)| ≤ 1/4)
    (hn : ∀ a, p a ≠ 0) (hp : ∀ a, p a = (‖p a‖ : ℂ) * unitTurn (x a))
    (hcount : q = 1 → (∑ i, ((I i).card : ℝ)) - Fintype.card ι + C.gaps +
      |(Fintype.card ι : ℝ) + C.gaps - d| ≤ E)
    (hloss : 720 * ((∑ i, ((I i).card : ℝ)) - Fintype.card ι + R * (C.gaps : ℝ)) ≤ E)
    (hgain : 4 * (completedCost n q m ((B : ℝ)/q) L (∑ i, log (scale (p i))) +
      4 * ∑ i, motionCost (2*B/q) R ((B : ℝ)/q) (x i) (gridTurn (g i)) (p i)) ≤ Δ) :
    SheetEstimate I d E Δ q := by
  refine ⟨fun hq1 => (discrepancy_completion C e I g hinj hin d).trans (hcount hq1),
    movedSamples B C e (fun a => ZMod.stdAddChar (g a)),
    fun i => ⟨(m : ℂ), fun r => movedSamples_zero C e _ i r⟩, ?_, ?_⟩
  · refine (sheetLoss_moved C e I g hq hsize hinj hin).trans ?_
    rw [mul_comm (720 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg _)
  · exact (sheetGain_motion C e hq hdet g x hinj (fun i r a ha =>
      (mem_filter.mp (hin i r a ha)).2) hR hr h hshort hn hp).trans hgain

theorem SheetBounds.of_completed {I : Fin n → Finset (ZMod B)} (hQ : 0 < Q)
    (hΔ : 0 ≤ Δ) (hw : ∀ q : ℕ, [NeZero q] → q ≤ Q → SheetEstimate I d E Δ q) :
    SheetBounds I Q d E Δ :=
  ⟨(hw 1 hQ).1 rfl, hΔ, fun q _ hq => (hw q hq).2⟩

end Schinzel.Grid
