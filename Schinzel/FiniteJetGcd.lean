module

public import Schinzel.FiniteJet

@[expose] public section

/-!
# The finite-place jet and the gcd of the differences

The absolute value of the gcd of the projected differences is their
diameter. An open ball of that radius cuts out a nonempty proper
subsum. The estimate in `FiniteJet` then gives the low-order jet.
-/

namespace Schinzel.FiniteJet

open Finset

variable {ι K : Type*} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
include hv

private theorem gcd_bound (s : Finset ι) (b : ι → ℤ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, v (b i) ≤ B) :
    v ((s.gcd fun i => (b i).natAbs : ℕ):K) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [gcd_empty, Nat.cast_zero, map_zero]
  | @insert i s hi ih =>
    let r := s.gcd fun i => (b i).natAbs
    have hr : v (r:K) ≤ B := ih fun j hj => h j (mem_insert_of_mem hj)
    rw [gcd_insert]
    change v ((Nat.gcd (b i).natAbs r : ℕ):K) ≤ B
    rw [← Int.natAbs_natCast r, ← Int.cast_natCast]
    change v (((b i).gcd r:ℤ):K) ≤ B
    rw [Int.gcd_eq_gcd_ab, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
    refine (hv _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_right (v.nonneg _) (integral_int hv _)).trans
        (h i (mem_insert_self ..))
    · rw [map_mul]
      exact (mul_le_of_le_one_right (v.nonneg _) (integral_int hv _)).trans hr

/-- A residue class of the normalized exponents. -/
theorem separation [CharZero K] {s : Finset ι} {a : ι → ℤ} {q : ℕ}
    (he : q = (s ×ˢ s).gcd (fun p => (a p.1 - a p.2).natAbs)) (hq : 0 < q) :
    ∃ p : ι → Prop, (∃ i ∈ s, p i) ∧ (∃ j ∈ s, ¬ p j) ∧
      ∀ i ∈ s, ∀ j ∈ s, p i → ¬ p j → v (q : K) ≤ v ((a i:K) - a j) := by
  have hs : s.Nonempty := by
    by_contra! h
    simp [h] at he
    omega
  obtain ⟨⟨j,i⟩, hji, hm⟩ := exists_max_image (s ×ˢ s)
    (fun u => v (((a u.1 - a u.2 : ℤ):K))) (hs.product hs)
  obtain ⟨hj,hi⟩ := mem_product.mp hji
  have hmax : v (q:K) ≤ v ((a j:K) - a i) := by
    rw [he, ← Int.cast_sub]
    exact gcd_bound hv (s ×ˢ s) (fun u => a u.1 - a u.2) (v.nonneg _) hm
  refine ⟨fun m => v ((a m:K) - a i) < v (q:K), ⟨i,hi,?_⟩, ⟨j,hj,not_lt.mpr hmax⟩, ?_⟩
  · dsimp only
    rw [sub_self, map_zero]
    exact v.pos (Nat.cast_ne_zero.mpr hq.ne')
  · intro k _ l _ hk hl
    by_contra! hh
    have hv' := hv (-((a k : K) - a l)) ((a k : K) - a i)
    rw [v.map_neg, show -((a k : K) - a l) + (a k - (a i:K)) = (a l:K) - a i by ring] at hv'
    exact hl (hv'.trans_lt (max_lt hh hk))

/-- If the total sum vanishes and no nonempty proper subsum vanishes,
a nonzero Taylor coefficient occurs in orders 1 through t-1. Its size
is controlled by one such subsum and the gcd alone. -/
theorem exists_jet [CharZero K] {s : Finset ι} {a : ι → ℤ} {q : ℕ} {c : ι → K}
    (he : q = (s ×ˢ s).gcd (fun p => (a p.1 - a p.2).natAbs)) (hq : 0 < q)
    (hzero : ∑ i ∈ s, c i = 0)
    (hproper : ∀ I : Finset ι, I.Nonempty → I ⊂ s → ∑ i ∈ I, c i ≠ 0) :
    ∃ I : Finset ι, I.Nonempty ∧ I ⊂ s ∧ ∃ k : ℕ, 0 < k ∧ k < s.card ∧
      jet s a c k ≠ 0 ∧ v (q:K)^(s.card - 1) * v (∑ i ∈ I, c i) ≤ v (jet s a c k) := by
  classical
  obtain ⟨p,⟨i,hi,hpi⟩,hp',hsep⟩ := separation hv he hq
  have hpos : (s.filter p).Nonempty := ⟨i,mem_filter.mpr ⟨hi,hpi⟩⟩
  have hlt : s.filter p ⊂ s := filter_ssubset.mpr hp'
  obtain ⟨k,hk,hm⟩ := exists_max_image (range s.card) (fun k => v (jet s a c k))
    (nonempty_range_iff.mpr (card_pos.mpr ⟨i,hi⟩).ne')
  have hb := split_bound hv s p a c (v.nonneg _) (integral_nat hv q) (v.nonneg _)
    hsep (fun l hl => hm l (mem_range.mpr hl))
  have hn : jet s a c k ≠ 0 := by
    have ht := (mul_pos (pow_pos (v.pos (Nat.cast_ne_zero.mpr hq.ne')) _)
      (v.pos (hproper _ hpos hlt))).trans_le hb
    intro e
    rw [e, map_zero] at ht
    exact lt_irrefl _ ht
  refine ⟨_,hpos,hlt,k,Nat.pos_of_ne_zero ?_, mem_range.mp hk,hn,hb⟩
  rintro rfl
  exact hn (by rwa [jet_zero])

/-- Logarithmic form of the finite-place estimate (mv:jet). -/
theorem log_jet [CharZero K] {s : Finset ι} {a : ι → ℤ} {q : ℕ} {c : ι → K}
    (he : q = (s ×ˢ s).gcd (fun p => (a p.1 - a p.2).natAbs)) (hq : 0 < q)
    (hzero : ∑ i ∈ s, c i = 0)
    (hproper : ∀ I : Finset ι, I.Nonempty → I ⊂ s → ∑ i ∈ I, c i ≠ 0)
    {E : ℝ} (hsub : ∀ I : Finset ι, I.Nonempty → I ⊂ s → -Real.log (v (∑ i ∈ I, c i)) ≤ E) :
    ∃ k : ℕ, 0 < k ∧ k < s.card ∧ jet s a c k ≠ 0 ∧
      -Real.log (v (jet s a c k)) ≤ E + ((s.card - 1 : ℕ):ℝ) * (-Real.log (v (q:K))) := by
  obtain ⟨I,hi,hs,k,hk,hk',hn,h⟩ := exists_jet hv he hq hzero hproper
  refine ⟨k,hk,hk',hn,?_⟩
  have hp := pow_pos (v.pos (Nat.cast_ne_zero.mpr hq.ne')) (s.card - 1)
  have hu := v.pos (hproper I hi hs)
  have hl := Real.log_le_log (mul_pos hp hu) h
  rw [Real.log_mul hp.ne' hu.ne', Real.log_pow] at hl
  linarith only [hl, hsub I hi hs]

end Schinzel.FiniteJet
