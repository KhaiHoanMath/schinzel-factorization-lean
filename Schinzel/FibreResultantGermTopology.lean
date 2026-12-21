module

public import Mathlib.Topology.Covering.Basic

@[expose] public section

/-!
# Finite disjoint families of branches

For a finite family of continuous sections enumerating the entire
fibre without collisions, the label of a point is locally constant.
Thus the projection of their union is evenly covered.
-/

namespace Schinzel
open Set Filter
open scoped Topology

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι]

/-- Projection of a two-coordinate locus onto its first coordinate. -/
def locusProj (S : Set (X × Y)) (p : S) : X := p.1.1

omit [T2Space Y] in
theorem locusProj_continuous (S : Set (X × Y)) : Continuous (locusProj S) :=
  continuous_subtype_val.fst

theorem evenlyCovered_of_branches (S : Set (X × Y)) {x : X} {U : Set X}
    (hx : x ∈ U) (hU : IsOpen U) (z : ι → X → Y)
    (hz : ∀ i, ContinuousOn (z i) U)
    (hinj : ∀ t ∈ U, Function.Injective (fun i => z i t))
    (hex : ∀ t ∈ U, ∀ y, (t,y) ∈ S ↔ ∃ i, z i t = y) :
    IsEvenlyCovered (locusProj S) x ι := by
  classical
  let P := (locusProj S) ⁻¹' U
  let a : P → U := fun p => ⟨p.val.val.1, p.property⟩
  let b : P → Y := fun p => p.val.val.2
  have hp : Continuous (fun p : P => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have ha : Continuous a := hp.fst.subtype_mk _
  have hb : Continuous b := hp.snd
  have hl (p : P) : ∃ i, z i (a p) = b p := (hex _ (a p).property _).mp p.val.property
  choose label hlabel using hl
  have hc (i) : Continuous (fun p : P => z i (a p)) :=
    (hz i).domRestrict.comp ha
  have hcLabel : Continuous label := by
    rw [continuous_iff_continuousAt]
    intro p
    have h : ∀ᶠ q in 𝓝 p, ∀ i, z i (a q) = b q → i = label p := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : i = label p
      · exact Eventually.of_forall fun _ _ => hi
      have hne : z i (a p) ≠ b p := by
        rw [← hlabel p]
        exact (hinj _ (a p).property).ne hi
      exact (((hc i).continuousAt.ne_iff_eventually_ne hb.continuousAt).mp hne).mono
        fun _ he hn => (he hn).elim
    exact EventuallyEq.continuousAt (y := label p) (h.mono fun q hq => hq _ (hlabel q))
  let sect : U × ι → P := fun v =>
    ⟨⟨(v.1, z v.2 v.1), (hex _ v.1.property _).mpr ⟨v.2, rfl⟩⟩, v.1.property⟩
  have hs : Continuous sect := by
    apply continuous_prod_of_discrete_right.mpr
    intro i
    exact ((continuous_subtype_val.prodMk
      (hz i).domRestrict).subtype_mk _).subtype_mk _
  refine ⟨inferInstance, U, hx, hU, hU.preimage (locusProj_continuous S),
    ⟨⟨fun p => (a p, label p), sect, ?_, ?_⟩, ha.prodMk hcLabel, hs⟩, fun _ => rfl⟩
  · intro p
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (hlabel p)))
  · intro v
    exact Prod.ext rfl (hinj _ v.1.property (hlabel (sect v)))

end Schinzel
