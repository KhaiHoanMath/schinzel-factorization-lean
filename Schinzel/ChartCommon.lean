module

public import Schinzel.ChartBasis
public import Schinzel.ChartFamilies
public import Schinzel.FiniteCommon

@[expose] public section

/-!
# Bounding a common factor by the spans of minimal vanishing sums

For each collection of short exponent differences choose coordinates on
the lattice it generates. The minimal blocks of both equations lift to
a finite family in these coordinates. A common nonunit divisor of the
lifts would pull back to a common nonunit divisor of the two equations.
The projected degree estimate therefore applies, and a finite maximum
makes the estimate independent of the collection of differences.
-/

namespace Schinzel
open Matrix
open scoped Classical Matrix Polynomial

variable {n : ℕ} {K : Type*} [Field K] {F G : Laurent K n}

/-- Work with a fixed nontrivial lattice of exponent differences. -/
private theorem chart_common_fixed (hi : Irreducible F) (hg : ¬ F ∣ G)
    (U : Finset (Vec n)) (hu : ∃ v ∈ U, v ≠ 0) :
    ∃ C : ℕ, ∀ (a : Vec n) (D t : ℕ), 0 < D → NoShortRelation (C * D) a →
      (∀ v ∈ U, (line a v).natAbs ≤ t) →
      ∀ (p : K[X]) [Fact (Irreducible p)] (hp : p.coeff 0 ≠ 0),
      p.toLaurent ∣ spec a F → p.toLaurent ∣ spec a G →
      (∀ H ∈ ({F,G} : Finset (Laurent K n)), ∀ s ⊆ H.coeff.support,
        MinimalSum (blockTerms H a p hp) s → ∀ v ∈ s, ∀ w ∈ s, w - v ∈ U) →
      D * p.natDegree < C * t := by
  obtain ⟨r, W, A, hr, _, hinj, hspan, hrad, hrel⟩ := chart_basis U hu
  obtain ⟨S, hS⟩ := chart_family F W
  obtain ⟨T, hT⟩ := chart_family G W
  obtain ⟨B, hB, hcommon⟩ := finite_common hr (S ∪ T)
  refine ⟨A * B, ?_⟩
  intro a D t hD ha ht p hpi hp hf' hg' hblocks
  have hlift (H) (hH : H ∈ ({F,G} : Finset (Laurent K n)))
      (s) (hs : s ⊆ H.coeff.support) (hm : MinimalSum (blockTerms H a p hp) s)
      (v) (hv : v ∈ s) (w) (hw : w ∈ s) : ∃ u : Vec r, u ᵥ* W = w - v :=
    hspan _ (hblocks H hH s hs hm v hv w hw)
  have hg0 : G ≠ 0 := by rintro rfl; exact hg (dvd_zero _)
  obtain ⟨s, hs, ⟨H, hH, hH0⟩, hsf, hds⟩ :=
    hS a p hp hi.ne_zero hf' (hlift F (by simp))
  obtain ⟨q, hq, _, hqg, hdq⟩ := hT a p hp hg0 hg' (hlift G (by simp))
  rw [Nat.mul_assoc] at ha
  have ha' := hrel a (B * D) ha
  refine lt_of_lt_of_le (hcommon _ _ hD ha' p hp (s ∪ q) (Finset.union_subset_union hs hq)
    ⟨H, Finset.mem_union_left _ hH, hH0⟩ ?_ ?_ hpi.out)
    ((hrad a t ht).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hB)))
  · intro R hR
    have h₁ := hsf R (fun X hX => hR X (Finset.mem_union_left _ hX))
    have h₂ := hqg R (fun X hX => hR X (Finset.mem_union_right _ hX))
    apply (chartPull_isUnit_iff W hinj R).mp
    exact (hi.dvd_iff.mp h₁).resolve_right (fun h => hg (h.dvd.trans h₂))
  · intro X hX
    exact (Finset.mem_union.mp hX).elim (hds X) (hdq X)

/-- A common prime divisor has degree controlled by the projections of
differences within individual minimal vanishing blocks. -/
theorem chart_common (hi : Irreducible F) (hg : ¬ F ∣ G) :
    ∃ C : ℕ, 0 < C ∧ ∀ (a : Vec n) (D t : ℕ), 0 < D → NoShortRelation (C * D) a →
      ∀ (p : K[X]) [Fact (Irreducible p)] (hp : p.coeff 0 ≠ 0),
      p.toLaurent ∣ spec a F → p.toLaurent ∣ spec a G →
      (∀ H ∈ ({F,G} : Finset (Laurent K n)), ∀ s ⊆ H.coeff.support,
        MinimalSum (blockTerms H a p hp) s → ∀ v ∈ s, ∀ w ∈ s,
          (line a (w - v)).natAbs ≤ t) → D * p.natDegree < C * t := by
  let S := F.coeff.support ∪ G.coeff.support
  let T := Finset.image₂ (· - ·) S S
  choose! C hC using chart_common_fixed hi hg
  refine ⟨T.powerset.sup C + 1, Nat.succ_pos _, ?_⟩
  intro a D t hD ha p hpi hp hf' hg' hblocks
  let U := T.filter (fun v => (line a v).natAbs ≤ t)
  have hmem (H) (hH : H ∈ ({F,G} : Finset (Laurent K n)))
      (s) (hs : s ⊆ H.coeff.support) (hm : MinimalSum (blockTerms H a p hp) s)
      (v) (hv : v ∈ s) (w) (hw : w ∈ s) : w - v ∈ U := by
    have hsub : H.coeff.support ⊆ S := by
      rcases Finset.mem_insert.mp hH with h|h
      · rw [h]; exact Finset.subset_union_left
      · rw [Finset.mem_singleton.mp h]; exact Finset.subset_union_right
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image₂.mpr ⟨w, hsub (hs hw), v, hsub (hs hv), rfl⟩,
        hblocks H hH s hs hm v hv w hw⟩
  have hu : ∃ v ∈ U, v ≠ 0 := by
    have hn : F.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_eq_zero.not.mpr hi.ne_zero)
    obtain ⟨s, hs, hm⟩ := minimal_sum_exists hn (sum_blockTerms F a p hp hf')
    obtain ⟨v, hv, w, hw, hvw⟩ := hm.exists_ne
      (fun i hi => blockTerms_ne_zero F a p hp (hs hi))
    exact ⟨w - v, hmem F (by simp) s hs hm v hv w hw, sub_ne_zero.mpr hvw.symm⟩
  have hle : C U ≤ T.powerset.sup C + 1 :=
    Nat.le_succ_of_le (Finset.le_sup (f := C) (Finset.mem_powerset.mpr (Finset.filter_subset _ _)))
  have ha' : NoShortRelation (C U * D) a :=
    fun v hv h => ha v hv fun i => (h i).trans (Nat.mul_le_mul_right _ hle)
  exact (hC U hu a D t hD ha' (fun v hv => (Finset.mem_filter.mp hv).2) p hp hf' hg' hmem).trans_le
    (Nat.mul_le_mul_right _ hle)

end Schinzel
