module

public import Schinzel.GridGainRegular

@[expose] public section

/-!
# Total loss for the moved samples

Every original point retained in the determinant has one grid label.
An injectivity test within individual sheets accounts for the retained
points. The added nodes are already separated on the regular m-gon.
-/

noncomputable section
namespace Schinzel.Grid
open Finset

variable {B n q m R : ℕ} [NeZero B] [NeZero q] [NeZero m]
  {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
  {s : ι → σ} {p : ι → ℂ}

omit [NeZero B] in
theorem gridSheet_card (I : Finset (ZMod B)) :
    (∑ r : ZMod q, ((gridSheet I r).card : ℝ)) = I.card := by
  have h : I.card = ∑ r : ZMod q, (gridSheet I r).card :=
    card_eq_sum_card_fiberwise (f := fun k : ZMod B => (k.val : ZMod q))
      (fun _ _ => mem_univ _)
  exact_mod_cast h.symm

theorem sheet_sum_card (e : Fin n × ZMod q ≃ σ) (u : ι → σ) :
    (∑ i, ∑ r, ((univ.filter fun a => u a = e (i,r)).card : ℝ)) = Fintype.card ι := by
  have h : (univ : Finset ι).card = ∑ t : σ, (univ.filter fun a => u a = t).card :=
    card_eq_sum_card_fiberwise (f := u) (fun _ _ => mem_univ _)
  rw [card_univ, ← e.sum_comp, Fintype.sum_prod_type] at h
  exact_mod_cast h.symm

/-- The original labels not represented in the minor and the additional
points are counted separately. -/
theorem sheetLoss_moved (C : SheetCompletion m s p) (e : Fin n × ZMod q ≃ σ)
    (I : Fin n → Finset (ZMod B)) (g : ι → ZMod B)
    (hq : q ≤ B) (hsize : m*q ≤ R*B)
    (hinj : ∀ i r, Set.InjOn g (univ.filter fun a => s a = e (i,r)))
    (hin : ∀ i r a, s a = e (i,r) → g a ∈ gridSheet (I i) r) :
    sheetLoss I (movedSamples B C e (fun a => ZMod.stdAddChar (g a))) ≤
      720 * (B : ℝ) * ((∑ i, ((I i).card : ℝ)) - Fintype.card ι + R * (C.gaps : ℝ)) := by
  let T (i : Fin n) (r : ZMod q) := univ.filter fun a => s a = e (i,r)
  let O (i : Fin n) (r : ZMod q) := gridSheet (I i) r \ (T i r).image g
  have hs (i : Fin n) (r : ZMod q) : (T i r).image g ⊆ gridSheet (I i) r := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
    exact hin i r a (mem_filter.mp ha).2
  have hc (i : Fin n) (r : ZMod q) : ((O i r).card : ℝ) =
      (gridSheet (I i) r).card - ((T i r).card : ℝ) := by
    dsimp only [O]
    rw [card_sdiff_of_subset (hs i r),
      Nat.cast_sub (card_le_card (hs i r)), card_image_of_injOn (hinj i r)]
  have h := sheetLoss_le hq I (movedSamples B C e (fun a => ZMod.stdAddChar (g a))) O
    (fun i r => addedLabels C (e (i,r))) (fun _ _ => addedPhase C)
    (fun _ _ => sdiff_subset) (fun i r => addedPhase_occupancy C (e (i,r)) hsize)
    (fun _ _ k _ l _ => addedPhase_span C k l) (by
      intro i r j _
      rw [movedSamples_grid]
      dsimp only [O]
      rw [Finset.sdiff_sdiff_eq_self (hs i r), coeff, sum_image (hinj i r)])
  refine h.trans_eq ?_
  have ht : (∑ i, ∑ r, ((T i r).card : ℝ)) = Fintype.card ι := sheet_sum_card e s
  have ha : (∑ i, ∑ r, ((addedLabels C (e (i,r))).card : ℝ)) = C.gaps := by
    simpa only [Fintype.card_fin, addedLabels] using sheet_sum_card e (fun j => (C.grid j).1)
  simp only [hc, sum_add_distrib, sum_sub_distrib, ← mul_sum, ha, ht, gridSheet_card]

end Schinzel.Grid
