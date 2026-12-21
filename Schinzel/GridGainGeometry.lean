module

public import Schinzel.GridGainBounds
public import Schinzel.GridSamplingCost
public import Schinzel.GridSamplingBudget

@[expose] public section

/-!
# A completed cover with assigned arguments

Index each retained point by a distinct pair consisting of its label
and a grid index. The sheet of that point is read off from the pair.
The absolute sum of the radial logarithms controls both the radial
motion and the loss from reflecting points outside the unit circle.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Real Matrix

variable {B n q m : ℕ} [NeZero B] [NeZero q] [NeZero m]
  {ι : Type*} [Fintype ι] {p : ι → ℂ} {d E Δ H L : ℝ}

def coverLabel (q : ℕ) [NeZero q] (a : Fin n × ZMod B) : Fin n × Fin q :=
  (a.1, (gridResidue q).symm (a.2.val : ZMod q))

private theorem scale_sum_le (hr : (∑ j, |log ‖p j‖|) ≤ H) : (∑ j, log (scale (p j))) ≤ H := by
  refine le_trans (sum_le_sum fun i _ => ?_) hr
  unfold scale
  rcases le_total 1 ‖p i‖ with h | h
  · rw [max_eq_right h]
    exact le_abs_self _
  · rw [max_eq_left h, log_one]
    exact abs_nonneg _

theorem estimate_of_fibre [NeZero n] (I : Fin n → Finset (ZMod B))
    (a : ι ↪ Fin n × ZMod B) (t : ι → ℂ)
    (C : SheetCompletion m (fun j => coverLabel q (a j)) p)
    (hB : 4 ≤ B) (hq : q ≤ B) (hsize : m*q ≤ 3*B)
    (hin : ∀ j, (a j).2 ∈ I (a j).1) (hp : ∀ j, p j = fibreExp (t j))
    (hshift : ∀ j, |(t j).re / (2*π) - gridTurn (a j).2| ≤ 1/(B : ℝ))
    (hr : (∑ j, |log ‖p j‖|) ≤ H)
    (hdet : L ≤ ∑ u, 2 * log ‖(vandermonde (C.points u)).det‖)
    (hcount : q = 1 → (∑ i, ((I i).card : ℝ)) - Fintype.card ι + C.gaps +
      |(Fintype.card ι : ℝ) + C.gaps - d| ≤ E)
    (hloss : 720 * ((∑ i, ((I i).card : ℝ)) - Fintype.card ι + 3 * (C.gaps : ℝ)) ≤ E)
    (hgain : 4 * (completedCost n q m ((B : ℝ)/q) L H +
      4 * (360 * (3 : ℝ) * ((Fintype.card ι : ℝ) * (2 * (2*π)^2) + (B : ℝ)/q * H))) ≤ Δ) :
    SheetEstimate I d E Δ q := by
  let e : Fin n × ZMod q ≃ Fin n × Fin q :=
    Equiv.prodCongr (Equiv.refl (Fin n)) (gridResidue q).symm
  let g (j : ι) := (a j).2
  let x (j : ι) := (t j).re / (2*π)
  have hp' (j : ι) : p j = (‖p j‖ : ℂ) * unitTurn (x j) := by
    rw [hp]; exact fibreExp_polar (t j)
  refine estimate_of_completion C e I g x hq hsize ?_ ?_ hdet (by decide)
    (c := 1) (by norm_num) (fun j => grid_shift_scaled q (hshift j))
    (fun j => grid_shift_short hB (hshift j)) (fun j => (hp j).symm ▸ fibreExp_ne_zero (t j))
    hp' hcount (by simpa using hloss) ?_
  · intro i r j hj k hk hjk
    exact a.injective (Prod.ext ((congrArg Prod.fst (mem_filter.mp hj).2).trans
      (congrArg Prod.fst (mem_filter.mp hk).2).symm) hjk)
  · intro i r j hj
    have hi : (a j).1 = i := congrArg Prod.fst hj
    refine mem_filter.mpr ⟨hi ▸ hin j, (gridResidue q).symm.injective ?_⟩
    exact congrArg Prod.snd hj
  · have hc := motionCost_sum q 3 univ x (fun j => gridTurn (g j)) p
      (fun j _ => hshift j)
    rw [card_univ, Nat.cast_ofNat] at hc
    refine le_trans ?_ hgain
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add
    · unfold completedCost
      gcongr
      exact scale_sum_le hr
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine hc.trans ?_
      gcongr

end Schinzel.Grid
