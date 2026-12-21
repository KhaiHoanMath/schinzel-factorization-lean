module

public import Schinzel.FiniteContactPlace

@[expose] public section

/-!
# Grouping the conjugate roots at one place

The roots are distinct in a common algebraically closed valued field.
The direction omitted in setting up the auxiliary curve may vary with
the root. Each critical point occurs just once in the final finite set.
-/

noncomputable section
namespace Schinzel.FiniteContact

open Finset Real

/-- A critical point together with its curve and order. -/
structure Record (β K : Type*) where
  index : β
  t : K
  u : K
  j : ℕ

variable {K ι κ β : Type*} [Field K] {s : Finset ι} {a : ι → ℤ} {b : β → ι → ℤ}
  {c : ι → K} {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
  {S : Finset κ} {x : κ → K} {q : ℕ} {E : κ → ℝ}
  {B : β → K → K → ℝ}

def charge (v : AbsoluteValue K ℝ) (s : Finset ι) (a : ι → ℤ) (b : β → ι → ℤ)
    (c : ι → K) (B : β → K → K → ℝ) (r : Record β K) :=
  B r.index r.t r.u + pointCost v s a (b r.index) c r.t r.u r.j

def Occurs (v : AbsoluteValue K ℝ) (s : Finset ι) (a : ι → ℤ) (b : β → ι → ℤ)
    (c : ι → K) (S : Finset κ) (x : κ → K) (r : Record β K) : Prop :=
  (∃ i ∈ S, Assigned v s a (b r.index) c (x i) r.t r.u) ∧
  Order s a (b r.index) c r.t r.u r.j ∧
  Other v s a (b r.index) c r.t r.u r.j

theorem Occurs.unique {r r' : Record β K}
    (h : Occurs v s a b c S x r) (h' : Occurs v s a b c S x r')
    (hi : r.index = r'.index) (ht : r.t = r'.t) (hu : r.u = r'.u) : r = r' := by
  rcases r with ⟨l,t,u,j⟩
  rcases r' with ⟨l',t',u',j'⟩
  dsimp only at hi ht hu
  subst l' t' u'
  exact congrArg (Record.mk l t u) (h.2.1.unique h'.2.1)

include hv

private theorem groups_bound [DecidableEq (Record β K)]
    (g : κ → Record β K) (hinj : Set.InjOn x S)
    (hr : ∀ i ∈ S, ∑ l ∈ s, values a c (x i) l = 0)
    (hm : ∀ i ∈ S, ∀ l t u, Assigned v s a (b l) c (x i) t u →
      0 ≤ B l t u ∧ ∀ k ∈ s, v (c k * t ^ a k) ≤ exp (B l t u))
    (hass : ∀ i ∈ S, Assigned v s a (b (g i).index) c (x i) (g i).t (g i).u)
    (ho : ∀ i ∈ S, Order s a (b (g i).index) c (g i).t (g i).u (g i).j) :
    ∑ i ∈ S, -log (v ((g i).t / x i - 1)) ≤
      ∑ r ∈ S.image g, charge v s a b c B r := by
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem g hi)]
  refine sum_le_sum fun r hr' => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr'
  obtain ⟨hb,hc⟩ := hm i hi _ _ _ (hass i hi)
  simp_rw [charge]
  let T := S.filter (fun j => g j = g i)
  have hsub : T ⊆ S := filter_subset _ _
  have hs (j : κ) (hj : j ∈ T) : g j = g i := (mem_filter.mp hj).2
  have h' (j : κ) (hj : j ∈ T) :
      Assigned v s a (b (g i).index) c (x j) (g i).t (g i).u := by
    rw [← hs j hj]
    exact hass j (hsub hj)
  refine Eq.trans_le ?_ (group_cost hv (ho i hi) hb hc (S := T)
    (hinj.mono hsub) (fun j hj => hr j (hsub hj)) h')
  exact sum_congr rfl (fun j hj => by rw [hs j hj])
/-- Simultaneous estimate over any subset of the conjugates away
from the primes already charged to the different. -/
theorem many_roots [IsAlgClosed K] [CharZero K] [Nonempty β]
    (he : q = (s ×ˢ s).gcd (fun p => (a p.1 - a p.2).natAbs)) (hq : 0 < q)
    (hsep : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0) (hint : ∀ i ∈ s, v (c i) ≤ 1)
    (hx : ∀ i ∈ S, x i ≠ 0) (hinj : Set.InjOn x S)
    (hr : ∀ i ∈ S, MinimalSum (values a c (x i)) s)
    (ha : ∀ i ∈ S, response s a c (x i) ≠ 0)
    (hb : ∀ i ∈ S, ∃ l, slope s (b l) (values a c (x i)) ≠ 0 ∧
      Allowance v s a (b l) c (x i) q (E i))
    (hn : ∀ i ∈ S, ¬ ∃ p j : ℕ, p.Prime ∧ 0 < j ∧
      v (response s a c (x i))^j = v (p:K)^(j-1))
    (hm : ∀ i ∈ S, ∀ l t u, Assigned v s a (b l) c (x i) t u →
      0 ≤ B l t u ∧ ∀ k ∈ s, v (c k * t ^ a k) ≤ exp (B l t u)) :
    ∃ T : Finset (Record β K), (∀ r ∈ T, Occurs v s a b c S x r) ∧
      (∑ i ∈ S, max 0 (-log (v (response s a c (x i))))) ≤
        3 * s.card * (∑ i ∈ S, E i) + s.card * ∑ r ∈ T, charge v s a b c B r := by
  classical
  let W := fun i => max 0 (-log (v (response s a c (x i))))
  let P := fun i => 3 * s.card * E i < W i
  let U := S.filter P
  have hsub : U ⊆ S := filter_subset _ _
  have hrecord (i : κ) (hi : i ∈ U) : ∃ r : Record β K,
      Assigned v s a (b r.index) c (x i) r.t r.u ∧
      Order s a (b r.index) c r.t r.u r.j ∧ Other v s a (b r.index) c r.t r.u r.j ∧
      W i ≤ 3 * s.card * E i + s.card * (-log (v (r.t / x i - 1))) := by
    obtain ⟨l,hb',hE⟩ := hb i (hsub hi)
    obtain ⟨t,u,j,hass,ho,hle⟩ := (normalized_local hv he hq hsep hc hint (hx i (hsub hi))
      (hr i (hsub hi)) (ha i (hsub hi)) hb' hE).resolve_left
        (not_le.mpr (mem_filter.mp hi).2)
    refine ⟨⟨l,t,u,j⟩,hass,ho,?_,hle⟩
    intro p hp hp' hvp ht hl hu hu'
    have good := hass.good ho hp hp' hvp ht hu' hint hl hu
    exact hn i (hsub hi) ⟨p,j,hp,good.positive,sparse_equation hv good (hr i (hsub hi)).2.1⟩
  have : Nonempty (Record β K) := ⟨⟨Classical.arbitrary β,0,0,0⟩⟩
  choose! g hg using hrecord
  refine ⟨U.image g,?_,?_⟩
  · intro r hr'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr'
    exact ⟨⟨i,hsub hi,(hg i hi).1⟩,(hg i hi).2.1,(hg i hi).2.2.1⟩
  have hgroup := groups_bound hv g (hinj.mono hsub) (fun i hi => (hr i (hsub hi)).2.1)
    (fun i hi => hm i (hsub hi)) (fun i hi => (hg i hi).1) (fun i hi => (hg i hi).2.1)
  have hh := sum_le_sum (s := U) (fun i hi => (hg i hi).2.2.2)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  have hlow : (∑ i ∈ S with ¬ P i, W i) ≤ 3 * s.card * ∑ i ∈ S with ¬ P i, E i := by
    rw [mul_sum]
    exact sum_le_sum fun _ hi => not_lt.mp (mem_filter.mp hi).2
  have heW : (∑ i ∈ U, W i) + (∑ i ∈ S with ¬ P i, W i) = ∑ i ∈ S, W i :=
    sum_filter_add_sum_filter_not _ P _
  have heE : (∑ i ∈ U, E i) + (∑ i ∈ S with ¬ P i, E i) = ∑ i ∈ S, E i :=
    sum_filter_add_sum_filter_not _ P _
  change (∑ i ∈ S, W i) ≤ _
  rw [← heW,← heE,mul_add,add_right_comm]
  exact add_le_add (hh.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hgroup (Nat.cast_nonneg _)) _)) hlow

end Schinzel.FiniteContact
