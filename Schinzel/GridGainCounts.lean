module

public import Schinzel.GridGainLoss

@[expose] public section

/-!
# Counts before and after completion

The number of retained points on each label is bounded both by the
original count and by qm. The two deficits control the deviation from
the target count d/n.
-/

namespace Schinzel.Grid
open Finset

variable {B n q m : ℕ} [NeZero B] [NeZero q] [NeZero m]
  {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ] {s : ι → σ} {p : ι → ℂ}

private theorem completion_fiber_le (C : SheetCompletion m s p) (t : σ) :
    (univ.filter fun a => s a = t).card ≤ m := by
  let r (a : ι) := C.order.symm (.inl a)
  have he (a : ι) : (r a).1 = s a := by
    have h := C.labels (r a).1 (r a).2
    rw [Prod.mk.eta] at h
    simpa [r] using h.symm
  have hi : Set.InjOn (fun a => (r a).2) ↑(univ.filter fun a => s a = t) := by
    intro a ha b hb h
    have he' : r a = r b := Prod.ext
      ((he a).trans (((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm).trans (he b).symm)) h
    exact Sum.inl_injective (C.order.symm.injective he')
  simpa using card_le_card_of_injOn (fun a => (r a).2) (fun _ _ => mem_univ _) hi

omit [NeZero B] in
theorem discrepancy_completion [NeZero n] (C : SheetCompletion m s p)
    (e : Fin n × ZMod q ≃ σ) (I : Fin n → Finset (ZMod B)) (g : ι → ZMod B)
    (hinj : ∀ i r, Set.InjOn g (univ.filter fun a => s a = e (i,r)))
    (hin : ∀ i r a, s a = e (i,r) → g a ∈ gridSheet (I i) r) (d : ℝ) :
    discrepancy I d ≤ (∑ i, ((I i).card : ℝ)) - Fintype.card ι + C.gaps +
      |(Fintype.card ι : ℝ) + C.gaps - d| := by
  let a (i : Fin n) := ∑ r : ZMod q, ((univ.filter fun t => s t = e (i,r)).card : ℝ)
  have ha : ∑ i, a i = (Fintype.card ι : ℝ) := sheet_sum_card e s
  have hlo (i : Fin n) : a i ≤ (I i).card := by
    rw [← gridSheet_card (q := q)]
    refine sum_le_sum fun r _ => Nat.cast_le.mpr ?_
    rw [← card_image_of_injOn (hinj i r)]
    apply card_le_card
    intro k hk
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hk
    exact hin _ _ _ (mem_filter.mp ht).2
  have hhi (i : Fin n) : a i ≤ (q : ℝ)*m := by
    have h := sum_le_sum (s := univ) fun r _ =>
      Nat.cast_le (α := ℝ) |>.mpr (completion_fiber_le C (e (i,r)))
    simpa only [a, sum_const, card_univ, ZMod.card, nsmul_eq_mul] using h
  have hcnt : (n : ℝ) * ((q : ℝ) * m) = (Fintype.card ι : ℝ) + C.gaps := by
    have h := C.count
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.mul_assoc] at h
    exact_mod_cast h.symm
  have hdiff : (n : ℝ) * |(q : ℝ)*m - d / n| = |(Fintype.card ι : ℝ) + C.gaps - d| := by
    conv_lhs =>
      lhs
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    rw [← abs_mul, mul_sub, hcnt, mul_div_cancel₀ d (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  unfold discrepancy
  calc
    _ ≤ ∑ i, (((I i).card : ℝ) - a i + ((q : ℝ)*m - a i) + |(q : ℝ)*m - d / n|) := by
      refine sum_le_sum fun i _ => abs_le.mpr ?_
      have h := le_abs_self ((q : ℝ)*m - d / n)
      have h' := neg_le_abs ((q : ℝ)*m - d / n)
      constructor <;> linarith [hlo i, hhi i]
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
        sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        nsmul_eq_mul, ha, hcnt, hdiff]
      ring

end Schinzel.Grid
