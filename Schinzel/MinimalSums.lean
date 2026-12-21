module

public import Schinzel.Laurent

@[expose] public section

/-!
# Minimal vanishing sums

A finite vanishing sum can be split into disjoint minimal vanishing
subsums. For divisibility arguments it suffices to remove these subsums
one at a time.
-/

namespace Schinzel

/-- A nonempty vanishing sum with no nonempty proper vanishing subsum. -/
def MinimalSum {ι E : Type*} [Field E] (c : ι → E) (s : Finset ι) : Prop :=
  s.Nonempty ∧ (∑ i ∈ s, c i) = 0 ∧
    ∀ t : Finset ι, t ⊂ s → t.Nonempty → (∑ i ∈ t, c i) ≠ 0

variable {ι E : Type*} [Field E] {s : Finset ι} {c : ι → E}

/-- Extract a minimal vanishing subsum. -/
theorem minimal_sum_exists (hne : s.Nonempty) (hz : ∑ i ∈ s, c i = 0) :
    ∃ t ⊆ s, MinimalSum c t := by
  classical
  revert hne hz
  refine Finset.strongInductionOn s ?_
  intro S ih hS hzero
  by_cases h : ∃ t : Finset ι, t ⊂ S ∧ t.Nonempty ∧ (∑ i ∈ t, c i) = 0
  · obtain ⟨t, ht, hne, hz⟩ := h
    obtain ⟨u, hu, hm⟩ := ih t ht hne hz
    exact ⟨u, hu.trans ht.1, hm⟩
  · exact ⟨S, Finset.Subset.refl _, hS, hzero, fun t ht hne hz => h ⟨t, ht, hne, hz⟩⟩

/-- Divisibility of the sums over every minimal block implies
divisibility of the whole sum, with values in a second ring. -/
theorem minimal_sum_dvd {R : Type*} [CommRing R] (f : ι → R) {r : R}
    (hz : ∑ i ∈ s, c i = 0)
    (h : ∀ t ⊆ s, MinimalSum c t → r ∣ ∑ i ∈ t, f i) : r ∣ ∑ i ∈ s, f i := by
  classical
  revert hz h
  refine Finset.strongInductionOn s ?_
  intro S ih hzero h
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Finset.sum_empty]
    exact dvd_zero _
  obtain ⟨t, ht, hm⟩ := minimal_sum_exists hS hzero
  have hz' := Finset.sum_sdiff ht (f := c)
  rw [hm.2.1, add_zero, hzero] at hz'
  rw [← Finset.sum_sdiff ht]
  exact dvd_add (ih _ (Finset.sdiff_ssubset ht hm.1) hz'
    fun u hu => h u (hu.trans Finset.sdiff_subset)) (h t ht hm)

/-- A minimal vanishing sum of nonzero terms has at least two indices. -/
theorem MinimalSum.exists_ne (h : MinimalSum c s) (hc : ∀ i ∈ s, c i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j := by
  obtain ⟨i, hi⟩ := h.1
  refine ⟨i, hi, ?_⟩
  by_contra hn
  have hs : s = {i} := by
    ext j
    rw [Finset.mem_singleton]
    exact ⟨fun hj => Classical.byContradiction fun hne => hn ⟨j, hj, Ne.symm hne⟩, fun he => he.symm ▸ hi⟩
  exact hc i hi (by simpa [hs] using h.2.1)

end Schinzel
