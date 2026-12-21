module

public import Schinzel.StableFactors
public import Schinzel.LogTransfer

@[expose] public section

/-!
# The prescribed lattice in the logarithmic range

For a fixed isogeny, separation and the choice of stable factors hold
outside finitely many hyperplanes. Only the irreducibility of their
nontorsion parts needs the additional restriction on the radius. The
finite collection of isogenies depends on the modulus alone.
-/

namespace Schinzel

variable {K : Type*} [Field K] {n : ℕ} {F : Laurent K n}

/-- Forget the image lattice while keeping the same finite family. -/
theorem LogFiniteRule.forget {e : ℕ} (h : LogFiniteRule F e) : LogFactorizationRule F := by
  obtain ⟨s,hs,ha⟩ := h
  refine ⟨s,hs,ha.mono ?_⟩
  rintro a ⟨U,hU,_,hb⟩
  exact ⟨U,hU,hb⟩

variable [NumberField K]

/-- Fix the factor list before choosing the line. A common cutoff for its
members suffices since every member is stable on the indicated lattice. -/
theorem log_rule_at_isogeny (hn : 2 ≤ n) (hf : Irreducible F) (hr : FullRank F)
    {U : Mat n} (hu : U.det ≠ 0)
    (hl : ∀ J : Laurent K n, Irreducible J → J ∣ pull U F →
      LogRange (fun b => StableAlong J b → Irreducible (core (spec b J)))) :
    ∃ l : List (Laurent K n), LogRange fun a =>
      U.mulVecLin.range = lattice (modulus hr) a →
        ∀ b, U.mulVec b = a → Induces F a U b l := by
  obtain ⟨l,hstable⟩ := stable_factors_at_isogeny hn hf hr hu
  have hlines : LogRange (fun b => ∀ J ∈ l, (Irreducible J ∧ J ∣ pull U F) →
      StableAlong J b → Irreducible (core (spec b J))) := by
    apply LogRange.list
    intro J _
    by_cases hj : Irreducible J ∧ J ∣ pull U F
    · exact (hl J hj.1 hj.2).mono fun _ h _ => h
    · exact ⟨0, fun _ _ _ _ _ h => (hj h).elim⟩
  refine ⟨l, (hstable.logRange.and (hlines.descend hu)).mono ?_⟩
  rintro a ⟨hs,hl'⟩ hlat b hb
  have h := hs hlat b hb
  apply h.induces_iff.mpr
  intro J hj
  obtain ⟨hi,_,hst⟩ := h.factors J hj
  exact hl' b hb J hj ⟨hi,(List.dvd_prod hj).trans h.source.symm.dvd⟩ hst

/-- The second Smith invariant gives one finite family of isogenies and a
single cutoff for every direction in the logarithmic range. -/
theorem log_finite_rule (hn : 2 ≤ n) (hf : Irreducible F) (hr : FullRank F)
    (hl : ∀ U : Mat n, U.det ≠ 0 → ∀ J : Laurent K n, Irreducible J → J ∣ pull U F →
      LogRange (fun b => StableAlong J b → Irreducible (core (spec b J)))) :
    LogFiniteRule F (modulus hr) := by
  have he : 0 < modulus hr := (Smith.uniform_list_second.{_,0,0} (F := F) hn hr).1
  obtain ⟨s,hs,ha⟩ := finite_isogenies (n := n) he
  have hall : LogRange (fun a => ∀ U ∈ s, U.mulVecLin.range = lattice (modulus hr) a →
      ∀ b, U.mulVec b = a → ∃ l, Induces F a U b l) := by
    apply LogRange.all
    intro U hU
    obtain ⟨l,h⟩ := log_rule_at_isogeny hn hf hr (hs U hU) (hl U (hs U hU))
    exact h.mono fun _ h' hlat b hb => ⟨l,h' hlat b hb⟩
  refine ⟨s,hs,hall.mono ?_⟩
  intro a h
  obtain ⟨U,hU,hlat,b,hb⟩ := ha a
  exact ⟨U,hU,hlat,b,h U hU hlat b hb⟩

end Schinzel
