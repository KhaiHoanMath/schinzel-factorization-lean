module

public import Schinzel.Laurent
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Cutting a vanishing sum at a gap

Scan exponents in increasing order, keeping together all successive terms
with the same weight. A change of weight forces a gap. If the initial
block sums to zero, it can be discarded from both the weighted and the
unweighted sum.
-/

namespace Schinzel
open scoped Classical

variable {n : ℕ} {s : Finset (Vec n)} {a u : Vec n} {g : ℕ}
  {E : Type*} [Field E] {c : Vec n → E}

private theorem gap_cut_of_weights {d : Vec n → E}
    (hz : ∑ i ∈ s, c i = 0) (hne : (∑ i ∈ s, d i * c i) ≠ 0)
    (hd : ∀ v ∈ s, ∀ w ∈ s, (line a w - line a v).natAbs ≤ g → d v = d w) :
    ∃ (t r : Finset (Vec n)) (b : ℤ), t ⊆ s ∧ r ⊆ s ∧
      (∀ i ∈ t, b + g ≤ line a i) ∧ (∀ i ∈ r, line a i ≤ b) ∧
      (∑ i ∈ t, c i) + (∑ i ∈ r, c i) = 0 ∧ (∑ i ∈ t, c i) ≠ 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact (hne Finset.sum_empty).elim
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image s (line a) hs
    have hdiff : (s.filter fun i => d i ≠ d x).Nonempty := by
      by_contra h
      have he (i) (hi : i ∈ s) : d i = d x := by
        by_contra h'
        exact h ⟨i, Finset.mem_filter.mpr ⟨hi, h'⟩⟩
      apply hne
      rw [Finset.sum_congr rfl (fun i hi => congrArg (fun z => z * c i) (he i hi)),
        ← Finset.mul_sum, hz, mul_zero]
    obtain ⟨y, hy, hfirst⟩ := Finset.exists_min_image _ (line a) hdiff
    obtain ⟨hys, hyx⟩ := Finset.mem_filter.mp hy
    have hlt : line a x < line a y :=
      (hmin y hys).lt_of_ne fun h => hyx (hd y hys x hx (by omega))
    let p := fun i => line a i < line a y
    let r := s.filter p
    let t := s.filter fun i => ¬p i
    have hr : r ⊆ s := Finset.filter_subset _ _
    have ht : t ⊆ s := Finset.filter_subset _ _
    have hwt (i : Vec n) (hi : i ∈ r) : d i = d x := by
      by_contra h
      exact (Finset.mem_filter.mp hi).2.not_ge
        (hfirst i (Finset.mem_filter.mpr ⟨hr hi, h⟩))
    have hsum (f : Vec n → E) : ∑ i ∈ t, f i + ∑ i ∈ r, f i = ∑ i ∈ s, f i :=
      Finset.sum_filter_not_add_sum_filter s p f
    have hzero := (hsum c).trans hz
    by_cases htop : (∑ i ∈ t, c i) = 0
    · have hbot : (∑ i ∈ r, c i) = 0 := by rwa [htop, zero_add] at hzero
      have hne' : (∑ i ∈ t, d i * c i) ≠ 0 := by
        intro he
        apply hne
        rw [← hsum, he, zero_add]
        rw [Finset.sum_congr rfl (fun i hi => congrArg (fun z => z * c i) (hwt i hi)),
          ← Finset.mul_sum, hbot, mul_zero]
      have hsub : t ⊂ s := Finset.filter_ssubset.mpr ⟨x, hx, not_not.mpr hlt⟩
      obtain ⟨t', r', b, ht', hr', hrest⟩ := ih t hsub htop hne'
        (fun i hi j hj => hd i (ht hi) j (ht hj))
      exact ⟨t', r', b, ht'.trans ht, hr'.trans ht, hrest⟩
    refine ⟨t, r, line a y - g, ht, hr, ?_, ?_, hzero, htop⟩
    · intro i hi
      have hi' : ¬line a i < line a y := (Finset.mem_filter.mp hi).2
      omega
    · intro i hi
      have hlt' : line a i < line a y := (Finset.mem_filter.mp hi).2
      by_contra hg
      exact hyx ((hd y hys i (hr hi) (by omega)).trans (hwt i hi))

/-- A coset with nonzero partial sum detects a gap separating two
nonzero subsums of opposite sign. -/
theorem gap_cut (hz : ∑ i ∈ s, c i = 0)
    (hne : ¬ ∀ v ∈ s, (∑ w ∈ s with ∃ k : ℤ, w - v = k • u, c w) = 0)
    (hpar : ∀ v ∈ s, ∀ w ∈ s, (line a w - line a v).natAbs ≤ g → ∃ k : ℤ, w - v = k • u) :
    ∃ (t r : Finset (Vec n)) (b : ℤ), t ⊆ s ∧ r ⊆ s ∧
      (∀ i ∈ t, b + g ≤ line a i) ∧ (∀ i ∈ r, line a i ≤ b) ∧
      (∑ i ∈ t, c i) + (∑ i ∈ r, c i) = 0 ∧ (∑ i ∈ t, c i) ≠ 0 := by
  push Not at hne
  obtain ⟨v, _, hv⟩ := hne
  let d (x : Vec n) : E := if ∃ k : ℤ, x - v = k • u then 1 else 0
  apply gap_cut_of_weights (d := d) hz
  · simpa only [d, ite_mul, one_mul, zero_mul, Finset.sum_filter] using hv
  intro x hx y hy h
  obtain ⟨k, hk⟩ := hpar x hx y hy h
  have he : (∃ i : ℤ, x - v = i • u) ↔ ∃ j : ℤ, y - v = j • u := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨k + i, by rw [add_smul, ← hk, ← hi]; abel⟩
    · rintro ⟨j, hj⟩
      exact ⟨j - k, by rw [sub_smul, ← hk, ← hj]; abel⟩
  simp only [d, he]

end Schinzel
