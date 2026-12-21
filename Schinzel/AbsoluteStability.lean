module

public import Schinzel.GeometricLines
public import Schinzel.TransferRelations

@[expose] public section

/-!
# Stability over the algebraic closure

First pass to an absolute component, with arithmetic stability.
Use the second Smith invariant over the algebraic closure to choose
a finite set of pullbacks. On the chosen pullback, arithmetic stability
keeps the equation irreducible. Each absolute component of this new
equation is geometrically stable along the lifted direction.
-/

noncomputable section
namespace Schinzel
open Matrix
open scoped Matrix

universe u
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {F : Laurent K n}

theorem StableAlong.of_geometric {a : Vec n} (hs : StableAlong (geometric F) a) :
    StableAlong F a := by
  intro U hu h
  apply irreducible_of_geometric
  rw [geometric_pull]
  exact hs U hu h

/-- Both the equation and every pullback used to test stability are
irreducible over the algebraic closure. The target field is unchanged. -/
def AbsolutelyStableLines (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ J : Laurent K n, Irreducible (geometric J) → FullRank J →
    Outside (fun a => coordGcd a = 1 → StableAlong (geometric J) a →
      Irreducible (core (spec a J)))

theorem GeometricPrimitive.absolute (h : GeometricPrimitive K n) :
    AbsolutelyStableLines K n := by
  intro J hi hr
  exact (h J hi hr).mono fun _ ha hp hs => ha hp hs.of_geometric

theorem geometricPrimitive_of_absolute (hn : 2 ≤ n)
    (h : ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
      AbsolutelyStableLines L n) : GeometricPrimitive K n := by
  classical
  intro J hj hr
  have hrg : FullRank (geometric J) := by simpa only [FullRank, support_geometric] using hr
  let e := modulus hrg
  have he : 0 < e := (Smith.uniform_list_second.{_,0,0} (F := geometric J) hn hrg).1
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨U, hU, hL⟩ := residue_isogenies (n := n) he
  have hall : Outside (fun a => ∀ c ∈ (Finset.univ : Finset (Fin n → ZMod e)),
      (U c).mulVecLin.range = lattice e a → coordGcd a = 1 → StableAlong J a →
        Irreducible (core (spec a J))) := by
    apply Outside.all
    intro c _
    have hex (a : Vec n) (ha : (U c).mulVecLin.range = lattice e a) :
        a ∈ (U c).mulVecLin.range := by rw [ha]; exact mem_lattice e a
    by_cases hi : Irreducible (pull (U c) J)
    · obtain ⟨L, hl, g, hg, rg, _, hs, ht⟩ :=
        geometric_line_descent hn hi (hr.pull (hU c))
      have ho := ht.and (h L hl g hg rg)
      refine (ho.descend (hU c)).mono ?_
      intro a ha hlat hp _
      obtain ⟨b, hb⟩ := LinearMap.mem_range.mp (hex a hlat)
      change U c *ᵥ b = a at hb
      have hpb : coordGcd b = 1 := Nat.eq_one_of_dvd_one
        (by rw [← hp, ← hb]; exact coordGcd_dvd_mulVec _ _)
      have hh : StableAlong (geometric g) b := by
        apply hs
        intro H hH hd
        rw [geometric_pull] at hd
        exact stable_of_lattice hj.ne_zero (countComparison_second hj hrg)
          (hU c) hlat hb hH hd
      have hir := (ha b hb).1 ((ha b hb).2 hpb hh)
      rwa [spec_pull, hb] at hir
    exact ⟨∅, fun a _ hlat _ hst => (hi (hst _ (hU c) (hex a hlat))).elim⟩
  exact hall.mono fun a ha => ha _ (Finset.mem_univ _) (hL a)

theorem theoremA_iff_absolutely_stable :
    (∀ (K : Type u) [Field K] [NumberField K], TheoremA K n) ↔
      (∀ (K : Type u) [Field K] [NumberField K], ∀ r : ℕ, 2 ≤ r → r ≤ n →
        AbsolutelyStableLines K r) := by
  rw [theoremA_iff_geometric_primitive]
  constructor
  · exact fun h E _ _ r h2 hr => (h E r h2 hr).absolute
  intro h E _ _ r h2 hr
  apply geometricPrimitive_of_absolute h2
  intro L hl
  let _ : NumberField L := NumberField.of_module_finite E _
  exact h L r h2 hr

end Schinzel
