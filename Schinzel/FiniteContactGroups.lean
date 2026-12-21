module

public import Schinzel.FiniteContactBudget
public import Schinzel.RamHeightJet

@[expose] public section

/-!
# From an assigned point to the two types of cost

The order and leading coefficient are defined before any monomial
shift. The good-contact test therefore uses the same jet as the
grouped bound and the height estimate at a critical point.
-/

noncomputable section
namespace Schinzel.FiniteContact

open Finset FiniteJet Real

variable {K ι κ : Type*} [Field K] {s : Finset ι} {a b : ι → ℤ} {c : ι → K}
  {x t u : K} {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {j p : ℕ}

structure Order (s : Finset ι) (a b : ι → ℤ) (c : ι → K) (t u : K) (j : ℕ) : Prop where
  lower : 2 ≤ j
  upper : j < s.card
  zeros : ∀ k < j, jet s a (weight a b c t u) k = 0
  leading : jet s a (weight a b c t u) j ≠ 0

theorem Order.unique {j' : ℕ} (h : Order s a b c t u j) (h' : Order s a b c t u j') :
    j = j' := by
  rcases lt_trichotomy j j' with hl|he|hl
  · exact (h.leading (h'.zeros j hl)).elim
  · exact he
  · exact (h'.leading (h.zeros j' hl)).elim

theorem Assigned.nonempty (h : Assigned v s a b c x t u) : s.Nonempty := by
  by_contra! he
  exact h.smooth (by simp [transverse,he])

include hv

theorem Assigned.order [CharZero K] (h : Assigned v s a b c x t u)
    (ha : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0) : ∃ j, Order s a b c t u j := by
  have hu : u ≠ 0 := by
    intro he
    have := unit_of_near hv h.near
    simp [he] at this
  have hn (i : ι) (hi : i ∈ s) : weight a b c t u i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hc _ hi) (zpow_ne_zero _ h.centre)) (zpow_ne_zero _ hu)
  obtain ⟨k,hk,hs,hz,hl,_⟩ := Critical.first_jet h.nonempty ha hn h.curve h.critical
  exact ⟨k+1,by omega,hs,fun i hi => hz i (by omega),hl⟩

omit hv in
theorem Assigned.good (h : Assigned v s a b c x t u) (ho : Order s a b c t u j)
    (hp : p.Prime) (hchar : s.card ≤ p) (hover : v (p:K) < 1)
    (ht : v t = 1) (hs : v (u-1) = v (p:K)) (hc : ∀ i ∈ s, v (c i) ≤ 1)
    (hl : v (jet s a (weight a b c t u) j) = 1)
    (ha : v (transverse s a b c t u) = 1) : Good v s a b c x t u p j :=
  ⟨hp,lt_of_lt_of_le (by decide : 0 < 2) ho.lower,ho.upper.trans_le hchar,hover,
    ht,h.close,hs,hc,ho.zeros,hl,ha⟩

/-- One charge per group, stated with both positive derivative costs
to avoid a case distinction in global summations. -/
def pointCost (v : AbsoluteValue K ℝ) (s : Finset ι) (a b : ι → ℤ) (c : ι → K)
    (t u : K) (j : ℕ) : ℝ :=
  max 0 (-log (v (transverse s a b c t u))) +
  max 0 (-log (v (jet s a (weight a b c t u) j))) +
  max 0 (-log (v (u-1)))

omit hv in
theorem pointCost_nonneg : 0 ≤ pointCost v s a b c t u j :=
  add_nonneg (add_nonneg (le_max_left ..) (le_max_left ..)) (le_max_left ..)
theorem group_cost (ho : Order s a b c t u j)
    {B : ℝ} (hB : 0 ≤ B) (hm : ∀ i ∈ s, v (c i * t ^ a i) ≤ exp B)
    {S : Finset κ} {x : κ → K} (hinj : Set.InjOn x S)
    (hr : ∀ i ∈ S, ∑ l ∈ s, c l * x i ^ a l = 0)
    (h : ∀ i ∈ S, Assigned v s a b c (x i) t u) :
    ∑ i ∈ S, -log (v (t / x i - 1)) ≤ B + pointCost v s a b c t u j := by
  rcases S.eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,sum_empty]
    exact add_nonneg hB pointCost_nonneg
  have h' := h i hi
  by_cases hu : u = 1
  · subst u
    have h1 : weight a b c t 1 = (fun i => c i * t ^ a i) := by
      funext i; simp [weight]
    have hl := ho.leading
    have hz := ho.zeros
    rw [h1] at hl hz
    have hg := grouped_at_one hv h'.nonempty h'.centre (exp_pos B) hm hz hl S hinj hr
      (fun i hi => (h _ hi).close) (fun i hi => (h _ hi).distinct)
    rw [log_exp] at hg
    refine hg.trans (add_le_add_right ?_ _)
    rw [pointCost,h1]
    exact (le_add_of_nonneg_left (le_max_left ..)).trans (le_add_of_nonneg_right (le_max_left ..))
  obtain ⟨l,hl,hmax⟩ := exists_max_image s (fun i => v (c i * t ^ a i)) h'.nonempty
  have hp : 0 < v (c l * t ^ a l) := by
    by_contra! hn
    have hzero (i : ι) (hi : i ∈ s) : weight a b c t u i = 0 := by
      have he := le_antisymm ((hmax i hi).trans hn) (v.nonneg _)
      have hnz : c i * t ^ a i = 0 := by
        by_contra hne
        exact (v.pos hne).ne' he
      rw [weight,hnz,zero_mul]
    exact h'.smooth (sum_eq_zero fun i hi => by rw [hzero i hi,zero_mul])
  have hg := grouped_away hv h'.nonempty h'.centre hu h'.near hp hmax h'.curve
    (h'.small l hl) S hinj hr (fun i hi => (h _ hi).close)
  have hlog := Real.log_le_log hp (hm l hl)
  rw [log_exp] at hlog
  unfold pointCost
  linarith only [hg,hlog,le_max_left 0 (-log (v (jet s a (weight a b c t u) j))),
    le_max_right 0 (-log (v (u-1)))]

end Schinzel.FiniteContact
