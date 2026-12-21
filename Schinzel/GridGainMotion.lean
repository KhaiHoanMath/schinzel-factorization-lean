module

public import Schinzel.GridGainMoved
public import Schinzel.GridSamplingMotion

@[expose] public section

/-!
# From displacement of the retained points to the sheet gain

Apply the angular and radial dual estimates on each sheet. At the
summation step every retained point contributes its own displacement
cost exactly once, and no cost is charged to the added points.
-/

namespace Schinzel.Grid
open Finset Real Matrix

variable {B n q m R : ℕ} [NeZero B] [NeZero q] [NeZero m]
  {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
  {s : ι → σ} {p : ι → ℂ}

theorem sheetGain_motion (C : SheetCompletion m s p) (e : Fin n × ZMod q ≃ σ)
    (hq : q ≤ B) {L : ℝ} (hdet : L ≤ ∑ t, 2 * log ‖(vandermonde (C.points t)).det‖)
    (g : ι → ZMod B) (x : ι → ℝ)
    (hinj : ∀ i r, Set.InjOn g (univ.filter fun a => s a = e (i,r)))
    (hres : ∀ i r a, s a = e (i,r) → ((g a).val : ZMod q) = r)
    {c : ℝ} (hR : 0 < R) (hr : 1 + 2*c ≤ R)
    (h : ∀ a, (B : ℝ) / q * |x a - gridTurn (g a)| ≤ c)
    (hshort : ∀ a, |x a - gridTurn (g a)| ≤ 1/4)
    (hn : ∀ a, p a ≠ 0) (hp : ∀ a, p a = (‖p a‖ : ℂ) * unitTurn (x a)) :
    sheetGain (movedSamples B C e (fun a => ZMod.stdAddChar (g a))) ≤ 4 *
      (completedCost n q m ((B : ℝ)/q) L (∑ i, log (scale (p i))) +
        4 * ∑ i, motionCost (2*B/q) R ((B : ℝ)/q) (x i) (gridTurn (g i)) (p i)) := by
  let cost (a : ι) := motionCost (2*B/q) R ((B : ℝ)/q) (x a) (gridTurn (g a)) (p a)
  let E (i : Fin n) (r : ZMod q) :=
    4 * ∑ a ∈ univ.filter (fun a => s a = e (i,r)), cost a
  have hC (i : Fin n) (r : ZMod q) : 0 ≤ E i r :=
    mul_nonneg (by norm_num) (sum_nonneg fun a _ => motionCost_nonneg _ _ (by positivity) _ _ _)
  have hsum : (∑ i, ∑ r, E i r) = 4 * ∑ a, cost a := by
    have ht := sum_fiberwise (univ : Finset ι) s cost
    rw [← e.sum_comp, Fintype.sum_prod_type] at ht
    simp only [E, ← mul_sum, ht]
  rw [show 4 * (∑ i, motionCost (2*B/q) R ((B : ℝ)/q) (x i) (gridTurn (g i)) (p i)) =
    (∑ i, ∑ r, E i r) from hsum.symm]
  refine sheetGain_moved C e hq hdet _ (fun i => by rw [ZMod.stdAddChar_apply, Circle.norm_coe])
    E hC ?_
  exact fun i r => grid_motion_dual hq hR g (hinj i r)
    (fun a ha => hres i r a (mem_filter.mp ha).2) hr (fun a _ => h a) (fun a _ => hshort a)
    p (fun a _ => hn a) (fun a _ => hp a)

end Schinzel.Grid
