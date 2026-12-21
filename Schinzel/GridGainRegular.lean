module

public import Schinzel.GridGainMoved
public import Schinzel.GridSamplingLoss

@[expose] public section

/-!
# Sampling the added points

The added points in a sheet are distinct vertices of a regular
m-gon. At the scale B/q, their occupancy is at most R as soon as
m q ≤ R B. This includes the zero-frequency count.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Real

variable {B q m R : ℕ} [NeZero B] [NeZero q] [NeZero m]
  {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
  {s : ι → σ} {p : ι → ℂ}

omit [Fintype ι] in
theorem regular_grid_occupancy (A : Finset ι) (f : ι → ZMod m)
    (hf : Set.InjOn f A) (hsize : m * q ≤ R * B) :
    ArcOccupancy A (fun k => gridTurn (f k)) ((B : ℝ)/q) R := by
  intro T ht hd
  by_cases hT : T.Nonempty
  · obtain ⟨i, hi, hmin⟩ := exists_min_image T (fun k => (f k).val) hT
    have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    have hB : 0 < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
    let a := (f i).val
    have hsub : T.image (fun k => (f k).val) ⊆ Ico a (a+R) := by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      refine mem_Ico.mpr ⟨hmin _ hj, ?_⟩
      have h := hd j hj i hi
      simp only [gridTurn] at h
      rw [← sub_div, abs_div, abs_of_pos hm, div_mul_div_comm,
        div_lt_one (mul_pos hq hm)] at h
      have h₁ := mul_le_mul_of_nonneg_left
        (le_abs_self (((f j).val : ℝ) - (f i).val)) hB.le
      have h₂ : (q : ℝ)*m ≤ B * (R : ℝ) := by
        rw [mul_comm, mul_comm (B : ℝ)]
        exact_mod_cast hsize
      have h₃ := lt_of_mul_lt_mul_left (h₁.trans_lt (h.trans_le h₂)) hB.le
      exact_mod_cast (sub_lt_iff_lt_add'.mp h₃)
    have hfi : Set.InjOn (fun k => (f k).val) T :=
      fun _ hk _ hl he => hf (ht hk) (ht hl) (ZMod.val_injective m he)
    have hc := card_le_card hsub
    rwa [card_image_of_injOn hfi, Nat.card_Ico, Nat.add_sub_cancel_left] at hc
  · rw [not_nonempty_iff_eq_empty.mp hT, card_empty]
    exact Nat.zero_le _

def addedLabels (C : SheetCompletion m s p) (t : σ) : Finset (Fin C.gaps) :=
  univ.filter fun k => (C.grid k).1 = t

def addedPhase (C : SheetCompletion m s p) (k : Fin C.gaps) : ℝ :=
  gridTurn (gridResidue m (C.grid k).2)

theorem addedPhase_occupancy (C : SheetCompletion m s p) (t : σ)
    (hsize : m * q ≤ R * B) :
    ArcOccupancy (addedLabels C t) (addedPhase C) ((B : ℝ)/q) R := by
  refine regular_grid_occupancy _ (fun k => gridResidue m (C.grid k).2) ?_ hsize
  intro i hi j hj he
  apply C.grid.injective
  exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    ((gridResidue m).injective he)

omit [DecidableEq σ] in
theorem addedPhase_span (C : SheetCompletion m s p) (i j : Fin C.gaps) :
    |addedPhase C i - addedPhase C j| ≤ 1 :=
  gridTurn_span _ _

omit [NeZero q] in
/-- Signed samples split exactly into original and added points,
including at zero frequency. -/
theorem movedSamples_grid {n : ℕ} (C : SheetCompletion m s p)
    (e : Fin n × ZMod q ≃ σ) (g : ι → ZMod B) (i : Fin n) (r : ZMod q) (j : ZMod B) :
    movedSamples B C e (fun a => ZMod.stdAddChar (g a)) i r j =
      (∑ a ∈ univ.filter (fun a => s a = e (i,r)), ZMod.stdAddChar (j * g a)) +
        circleCoeff (addedLabels C (e (i,r))) (addedPhase C) j := by
  let z := Sum.elim (fun a => ZMod.stdAddChar (g a)) (fun k => gridNode (C.grid k).2)
  have h := completion_sum C (e (i,r)) (fun a => z a ^ j.valMinAbs)
  refine h.trans ?_
  refine congrArg₂ (· + ·) (sum_congr rfl fun a _ => ?_) (sum_congr rfl fun k _ => ?_)
  · have hg := unitTurn_grid_pow (g a) j
    rw [unitTurn_grid] at hg
    exact hg
  · rw [addedPhase, unitTurn_grid]
    rfl

end Schinzel.Grid
