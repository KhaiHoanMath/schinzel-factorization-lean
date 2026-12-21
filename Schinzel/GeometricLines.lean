module

public import Schinzel.OrbitSpecialization
public import Schinzel.PrimitiveFactorization

@[expose] public section

/-!
# Reduction to absolutely irreducible equations

The base field changes with the chosen component. Its degree stays
fixed as the direction varies. No common-zero theorem in higher rank
is used here.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra

universe u
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {J : Laurent K n}

/-- One equation over a fixed finite extension suffices for every generic
direction, with the same direction and the same primitivity condition. -/
theorem geometric_line_descent (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K L)
      (g : Laurent L n), Irreducible (geometric g) ∧ FullRank g ∧
      (∀ a, StableAlong J a → StableAlong g a) ∧
      (∀ a, (∀ H, Irreducible H → H ∣ geometric J → StableAlong H a) →
        StableAlong (geometric g) a) ∧
      Outside (fun a => Irreducible (core (spec a g)) → Irreducible (core (spec a J))) := by
  obtain ⟨s, ⟨G, hG⟩, ha, hi, _, ht, hinv⟩ := geometric_orbit hj
  obtain ⟨L, hL, g, he, hs, hgeo, hfix⟩ := exists_coefficientField G
  let _ : NumberField L := NumberField.of_module_finite K _
  have hgi := hgeo (hi G hG).1
  have hgr : FullRank g := by
    unfold FullRank
    rw [hs]
    exact fullRank_geometric_factor hr ha hG (ht G hG)
  refine ⟨L, hL, g, hgi, hgr, fun _ => OrbitPull.stable ha ht hinv hG he hfix, ?_, ?_⟩
  · intro a hh U hu hu'
    rw [← geometric_pull, irreducible_geometric_iff_map_closure (AlgebraicClosure K),
      laurent_map_pull, he]
    exact hh G (hi G hG).1 ((Finset.dvd_prod_of_mem (fun H => H) hG).trans ha.symm.dvd)
      U hu hu'
  obtain ⟨R, hR, hnd⟩ := geometric_complement (L := L) (g := g) hj
    (he.symm ▸ (hi G hG).1) (by
      rw [he]
      exact (Finset.dvd_prod_of_mem (fun H => H) hG).trans ha.symm.dvd)
  have hgi' := irreducible_of_geometric hgi
  have hne : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  have hgne : Outside (fun a => spec a g ≠ 0) :=
    ⟨collisionSet g, fun _ => spec_ne_zero hgi'.ne_zero⟩
  refine ((hne.and (outside_core_nonunit hn hj hr)).and
    (hgne.and (outside_core_not_dvd hn hgi' hgr hnd))).mono ?_
  rintro a ⟨⟨hJ, hu⟩, hg, hsep⟩
  exact irreducible_of_component ha (ht G hG) he hR hJ hu hg hsep

/-- The primitive statement with absolute irreducibility of the equation.
Stability and the conclusion still refer to the given number field. -/
def GeometricPrimitive (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ J : Laurent K n, Irreducible (geometric J) → FullRank J →
    Outside (fun a => coordGcd a = 1 → StableAlong J a → Irreducible (core (spec a J)))

theorem primitive_of_geometric (hn : 2 ≤ n)
    (h : ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
      GeometricPrimitive L n) : PrimitiveLines K n := by
  intro F hf hr
  obtain ⟨L, hL, g, hi, hgr, hs, _, ht⟩ := geometric_line_descent hn hf hr
  exact (ht.and (h L hL g hi hgr)).mono fun a ha hp hst =>
    ha.1 (ha.2 hp (hs a hst))

/-- The universal number-field statement in fixed ambient dimension.
The finite extension used in the reverse implication depends only
on the equation, before the direction is chosen. -/
theorem theoremA_iff_geometric_primitive :
    (∀ (K : Type u) [Field K] [NumberField K], TheoremA K n) ↔
    (∀ (K : Type u) [Field K] [NumberField K], ∀ r : ℕ, 2 ≤ r → r ≤ n →
      GeometricPrimitive K r) := by
  constructor
  · intro h E _ _ r h2 hr F hi hf
    exact theoremA_iff_primitive_ranks.mp (h E) r h2 hr F (irreducible_of_geometric hi) hf
  intro h E _ _
  apply theoremA_of_primitive
  intro r h2 hr
  apply primitive_of_geometric h2
  intro L hL
  let _ : NumberField L := NumberField.of_module_finite E _
  exact h L r h2 hr

end Schinzel
