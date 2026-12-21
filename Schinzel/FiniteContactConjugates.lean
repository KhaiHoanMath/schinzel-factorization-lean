module

public import Schinzel.FiniteContactSpread

@[expose] public section

/-!
# The estimate on a common set of conjugates

The point costs are now intrinsic to the index and the critical
point. They have no dependence on the size of the assigned group.
-/

noncomputable section
namespace Schinzel.FiniteContact

open Finset NumberField Module Real
open scoped Classical

variable {K L ι κ β : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {s : Finset ι} {a e : ι → ℤ} {b : β → ι → ℤ} {q : ℕ} {c : ι → L} {x : κ → L}

def sizes {E : Type} [Field E] (v : AbsoluteValue E ℝ) (s : Finset ι)
    (a : ι → ℤ) (_ : β) (t _ : E) : ℝ :=
  ∑ i ∈ s, loss v ((t ^ a i)⁻¹)

def NoSimple (w : FinitePlace L) (y : L) : Prop :=
  ¬ ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ w y ^ j = w (p:L) ^ (j-1)

/-- At a fixed place of the splitting field. -/
theorem conjugates_at [Nonempty β] (w : FinitePlace L)
    {E : Type} [Field E] [CharZero E] [IsAlgClosed E] (ψ : L →+* E)
    (v : AbsoluteValue E ℝ) (hv : IsNonarchimedean v) (hψ : ∀ z, v (ψ z) = w z)
    (he : q = (s ×ˢ s).gcd (fun p => (a p.1 - a p.2).natAbs)) (hq : 0 < q)
    (hsep : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0) (hint : ∀ i ∈ s, w (c i) ≤ 1)
    (hspan : e ∈ Submodule.span ℤ (Set.range b))
    (S : Finset κ) (hx : ∀ i ∈ S, x i ≠ 0) (hinj : Set.InjOn x S)
    (hr : ∀ i ∈ S, MinimalSum (values a c (x i)) s)
    (ha : ∀ i ∈ S, response s a c (x i) ≠ 0)
    (hd : ∀ i ∈ S, slope s e (values a c (x i)) ≠ 0)
    (hn : ∀ i ∈ S, NoSimple w (response s a c (x i))) :
    ∃ T : Finset (Record β E), (∀ r ∈ T, Occurs v s a b (fun i => ψ (c i)) S
      (fun i => ψ (x i)) r) ∧
      (∑ i ∈ S, loss w.val (response s a c (x i))) ≤
        3 * s.card * (∑ i ∈ S, rootCost w.val s a e c (x i) q) +
        s.card * ∑ r ∈ T, charge v s a b (fun i => ψ (c i)) (sizes v s a) r := by
  let C := fun i => ψ (c i)
  let X := fun i => ψ (x i)
  have hbt (i : κ) (hi : i ∈ S) : ∃ l, slope s (b l) (values a C (X i)) ≠ 0 ∧
      Allowance v s a (b l) C (X i) q (rootCost w.val s a e c (x i) q) := by
    obtain ⟨_,⟨l,rfl⟩,hl⟩ := select_direction (v := w.val) w.add_le hspan (hd i hi)
    have hnz : slope s (b l) (values a c (x i)) ≠ 0 := by
      intro heq
      rw [heq,map_zero] at hl
      exact (w.val.pos (hd i hi)).not_ge hl
    refine ⟨l,?_,(rootCost_allowance (hd i hi) hl).map ψ hψ⟩
    rw [show values a C (X i) = (fun k => ψ (values a c (x i) k)) from
      funext (values_map ψ a c (x i)),slope_map]
    exact (map_ne_zero_iff ψ ψ.injective).mpr hnz
  have hcx (i : ι) (hi : i ∈ s) : v (C i) ≤ 1 := (hψ _).trans_le (hint i hi)
  have hx' : Set.InjOn X S := fun _ hi _ hj h => hinj hi hj (ψ.injective h)
  have hm (i : κ) (_ : i ∈ S) (l : β) (t u : E)
      (h : Assigned v s a (b l) C (X i) t u) :
      0 ≤ sizes v s a l t u ∧ ∀ k ∈ s, v (C k * t ^ a k) ≤ exp (sizes v s a l t u) := by
    refine ⟨sum_nonneg fun _ _ => loss_nonneg ..,?_⟩
    intro k hk
    rw [map_mul]
    apply (mul_le_of_le_one_left (v.nonneg _) (hcx _ hk)).trans
    rw [← Real.log_le_iff_le_exp (v.pos (zpow_ne_zero _ h.centre))]
    have he : loss v ((t^a k)⁻¹) ≤ sizes v s a l t u :=
      single_le_sum (f := fun j => loss v ((t^a j)⁻¹)) (fun _ _ => loss_nonneg ..) hk
    rw [loss,map_inv₀,log_inv,neg_neg] at he
    exact (le_max_right ..).trans he
  have h' := many_roots hv he hq hsep
    (fun i hi => (map_ne_zero_iff ψ ψ.injective).mpr (hc i hi)) hcx
    (fun i hi => (map_ne_zero_iff ψ ψ.injective).mpr (hx i hi)) hx'
    (fun i hi => minimal_map (hr i hi) ψ)
    (fun i hi => by
      change response s a C (X i) ≠ 0
      unfold C X; rw [response_map]
      exact (map_ne_zero_iff _ ψ.injective).mpr (ha i hi)) hbt
    (fun i hi => by
      simp only [response_map,← map_natCast ψ,hψ]
      exact hn i hi) hm
  simpa only [response_map,hψ,loss,FinitePlace.coe_apply] using h'

end Schinzel.FiniteContact
