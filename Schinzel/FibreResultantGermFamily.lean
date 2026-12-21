module

public import Schinzel.FibreResultantGerm
public import Schinzel.FibreResultantGermRegular
public import Schinzel.FibreResultantGermTopology
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# Simultaneous local labelling of a regular fibre

The branches through the n distinct roots at x stay distinct on a
common neighbourhood. Since every nearby polynomial has degree n,
these branches exhaust its roots.
-/

namespace Schinzel
open Polynomial Filter
open scoped Topology Classical

variable {F : Polynomial (ℂ[X])} {x : ℂ}

theorem fibre_label_regular_roots (hd : 0 < F.natDegree)
    (hx : (fibreExceptional F).eval x ≠ 0) :
    ∃ y : Fin F.natDegree → ℂ, Function.Injective y ∧
      ∀ i, fibreEval F (x, y i) = 0 := by
  let f := F.map (evalRingHom x)
  have hn : f ≠ 0 := ne_zero_of_natDegree_gt (hd.trans_eq (fibre_regular_degree hd hx).symm)
  have hc : Fintype.card f.roots.toFinset = F.natDegree := by
    rw [Fintype.card_coe]
    exact fibre_regular_card hd hx
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => ?_⟩
  exact (mem_roots hn).mp (Multiset.mem_toFinset.mp (e i).property)

theorem fibre_regular_roots_exhaust (hd : 0 < F.natDegree)
    (hx : (fibreExceptional F).eval x ≠ 0)
    {y : Fin F.natDegree → ℂ} (hinj : Function.Injective y)
    (hy : ∀ i, fibreEval F (x, y i) = 0) (z : ℂ) :
    fibreEval F (x,z) = 0 ↔ ∃ i, y i = z := by
  let f := F.map (evalRingHom x)
  have hn : f ≠ 0 := ne_zero_of_natDegree_gt (hd.trans_eq (fibre_regular_degree hd hx).symm)
  have hs : Finset.univ.image y ⊆ f.roots.toFinset := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (hy i))
  have he : Finset.univ.image y = f.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact (fibre_regular_card hd hx).le
  change f.IsRoot z ↔ _
  rw [← mem_roots hn, ← Multiset.mem_toFinset, ← he]
  simp

/-- A single neighbourhood on which all branches are holomorphic,
nonzero and pairwise distinct. -/
theorem fibre_local_branches (hd : 0 < F.natDegree) (hx : (fibreExceptional F).eval x ≠ 0) :
    ∃ z : Fin F.natDegree → ℂ → ℂ, ∀ᶠ t in 𝓝 x,
      (∀ i, AnalyticAt ℂ (z i) t ∧ z i t ≠ 0) ∧
      Function.Injective (fun i => z i t) ∧
      ∀ y, fibreEval F (t,y) = 0 ↔ ∃ i, z i t = y := by
  obtain ⟨y, hinj, hy⟩ := fibre_label_regular_roots hd hx
  have hr (i) := fibre_regular_root hd hx (y := y i) (hy i)
  let g (i) := fibreGerm (hy i) (hr i).2
  let z (i) := (g i).branch
  have he (i) : z i x = y i := (g i).at_base
  have hne : ∀ᶠ t in 𝓝 x, ∀ i, AnalyticAt ℂ (z i) t ∧ z i t ≠ 0 :=
    eventually_all.mpr fun i =>
      (g i).analytic.eventually_analyticAt.and ((g i).nonvanishing (hr i).1)
  have hpair : ∀ᶠ t in 𝓝 x, ∀ i j, i ≠ j → z i t ≠ z j t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hs : z i x ≠ z j x := by rw [he, he]; exact hinj.ne hij
    exact (((g i).analytic.continuousAt.ne_iff_eventually_ne
      (g j).analytic.continuousAt).mp hs).mono fun _ h _ => h
  have hv : ∀ᶠ t in 𝓝 x, ∀ i, fibreEval F (t, z i t) = 0 :=
    eventually_all.mpr fun i => (g i).root
  have hx' : ∀ᶠ t in 𝓝 x, (fibreExceptional F).eval t ≠ 0 :=
    (fibreExceptional F).continuous.continuousAt.eventually_ne hx
  refine ⟨z, ?_⟩
  filter_upwards [hne, hpair, hv, hx'] with t ha hi ht hreg
  have hti : Function.Injective (fun i => z i t) := fun i j he =>
    Classical.byContradiction fun h => hi i j h he
  exact ⟨ha, hti, fibre_regular_roots_exhaust hd hreg hti ht⟩

/-- The regular part of the curve is a finite covering, with fibres
of cardinality equal to the original degree in the outer variable. -/
theorem fibre_regular_evenlyCovered (hd : 0 < F.natDegree)
    (hx : (fibreExceptional F).eval x ≠ 0) :
    IsEvenlyCovered (locusProj {p | fibreEval F p = 0}) x (Fin F.natDegree) := by
  obtain ⟨z, hz⟩ := fibre_local_branches hd hx
  obtain ⟨U, hs, ho, hxU⟩ := mem_nhds_iff.mp hz
  exact evenlyCovered_of_branches _ hxU ho z
    (fun i t ht => ((hs ht).1 i).1.continuousAt.continuousWithinAt)
    (fun _ ht => (hs ht).2.1) (fun _ ht => (hs ht).2.2)

theorem fibre_covering (hd : 0 < F.natDegree) :
    IsCoveringMapOn (locusProj {p | fibreEval F p = 0})
      {t | (fibreExceptional F).eval t ≠ 0} :=
  fun _ hx => (fibre_regular_evenlyCovered hd hx).to_isEvenlyCovered_preimage

end Schinzel
