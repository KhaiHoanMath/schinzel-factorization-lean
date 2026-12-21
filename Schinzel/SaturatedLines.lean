module

public import Schinzel.SupportExponent
public import Schinzel.StablePush
public import Schinzel.AbsoluteStability

@[expose] public section

/-!
# Absolute irreducibility and the support lattice

Passing to a basis of all exponent differences changes a primitive
direction to one of bounded content. The bound depends on the original
equation, so it is essential that each fixed bound be allowed.
-/

noncomputable section
namespace Schinzel
open Smith Matrix
open scoped Matrix

universe u
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

/-- Test only absolutely irreducible Laurent equations whose exponent
differences generate the entire lattice. The content bound M is fixed
before taking the exceptional hyperplanes. -/
def SaturatedLines (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ Q : Laurent K n, Irreducible (geometric Q) → SaturatedSupport Q →
    ∀ M : ℕ, Outside (fun a => coordGcd a ≤ M → StableAlong (geometric Q) a →
      Irreducible (core (spec a Q)))

theorem LineTheorem.saturated (h : LineTheorem K n) : SaturatedLines K n := by
  intro Q hi hs _
  exact (h Q (irreducible_of_geometric hi) hs.fullRank).mono fun _ h' _ hs' => h' hs'.of_geometric

theorem SaturatedLines.primitive (h : SaturatedLines K n) : AbsolutelyStableLines K n := by
  intro J hJ hr
  have hj := irreducible_of_geometric hJ
  obtain ⟨B, Q, hb, hq, he⟩ := saturate_support hj.ne_zero hr
  have hi := geometric_irreducible_of_pull_associated hJ hb he
  have ht := h Q hi hq (lastInvariant (supportDifferences J))
  have hz : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  refine (hz.and (ht.pullback hb)).mono ?_
  rintro a ⟨ha, htest⟩ hprim hs
  have hle := Nat.le_of_dvd hr.supportInvariant_pos (hq.content_dvd hb he hprim)
  have hge : Associated (geometric J) (geometric (pull B Q)) :=
    he.map (AddMonoidAlgebra.mapRingHom (Vec n) (algebraMap K (AlgebraicClosure K)))
  rw [geometric_pull] at hge
  have hQ := htest hle (hs.push hb hge)
  have hass := he.map (spec a)
  rw [spec_pull] at hass
  have hn := hass.ne_zero_iff.mp ha
  exact ((isCore_core ha).unique ((isCore_core hn).transport hass)).symm.irreducible hQ

theorem theoremA_iff_saturated_lines :
    (∀ (K : Type u) [Field K] [NumberField K], TheoremA K n) ↔
      (∀ (K : Type u) [Field K] [NumberField K], ∀ r : ℕ, 2 ≤ r → r ≤ n →
        SaturatedLines K r) := by
  constructor
  · exact fun h E _ _ _ h2 hr => ((TheoremA.lower (h E) hr).line h2).saturated
  exact fun h => theoremA_iff_absolutely_stable.mpr
    fun E _ _ r h2 hr => (h E r h2 hr).primitive

end Schinzel
