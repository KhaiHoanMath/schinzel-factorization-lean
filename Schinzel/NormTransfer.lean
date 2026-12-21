module

public import Schinzel.NormCore
public import Schinzel.NormRank
public import Schinzel.NormPrime
public import Schinzel.NormCriterion
public import Schinzel.StableFactors
public import Schinzel.Equivalence

@[expose] public section

/-!
# Transfer from the rational case by the absolute norm

Suppose F occurs with multiplicity one in its rational norm. Each
irreducible factor of a nonsingular pullback inherits this property.
On stable lines the norm remains irreducible under every relevant
isogeny, so the rational line theorem gives irreducibility of its
specialized core. Descent then applies to each factor in the list for
the prescribed Smith modulus of F.
-/

namespace Schinzel
open AddMonoidAlgebra

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {F J : Laurent K n}

/-- The distinguished copy of F in the absolute norm has multiplicity one. -/
def SimpleNorm (F : Laurent K n) : Prop :=
  ¬ F ^ 2 ∣ mapRingHom (Vec n) (algebraMap ℚ K) (rationalNorm F)

/-- Multiplicity one passes to every irreducible factor on an isogeny. -/
theorem SimpleNorm.factor (hs : SimpleNorm F) {U : Mat n} (hu : U.det ≠ 0)
    (hf : Irreducible F) (hj : Irreducible J) (hd : J ∣ pull U F) : SimpleNorm J := by
  intro h
  apply factor_sq_not_dvd_pull hu hf (dvd_rationalNorm F) hs hj hd
  refine h.trans ?_
  rw [← laurent_map_pull, rationalNorm_pull]
  obtain ⟨Q, he⟩ := hd
  rw [he, rationalNorm_mul, map_mul]
  exact dvd_mul_right ..

/-- Taking the norm preserves stability along a direction. -/
theorem SimpleNorm.stableAlong (hs : SimpleNorm F) (hf : Irreducible F)
    {a : Vec n} (ha : StableAlong F a) : StableAlong (rationalNorm F) a := by
  intro U hu hU
  rw [rationalNorm_pull]
  have hi := ha U hu hU
  exact irreducible_rationalNorm hi (hs.factor hu hf hi dvd_rfl)

/-- On a stable line, the rational line theorem gives irreducibility
after removing the torsion factors over K. -/
theorem SimpleNorm.stable (hs : SimpleNorm F) (hl : LineTheorem ℚ n) (hn : 2 ≤ n)
    (hf : Irreducible F) (hr : FullRank F) :
    Outside (fun a => StableAlong F a → Irreducible (core (spec a F))) := by
  have hne : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hf.ne_zero⟩
  have hrat := hl _ (irreducible_rationalNorm hf hs) (hr.rationalNorm hf.ne_zero)
  refine ((hne.and (outside_core_nonunit hn hf hr)).and hrat).mono ?_
  rintro a ⟨⟨hp, hu⟩, h⟩ ha
  apply irreducible_core_of_rationalNorm hp hu
  rw [← spec_rationalNorm]
  exact h (hs.stableAlong hf ha)

/-- Use the stable factor list over K. Its prescribed modulus is
computed from F, independently of the modulus of the rational norm. -/
theorem SimpleNorm.finite_rule (hs : SimpleNorm F) (hl : LineTheorem ℚ n) (hn : 2 ≤ n)
    (hf : Irreducible F) (hr : FullRank F) : FiniteRule F (modulus hr) := by
  apply finite_rule_of_fixed (Smith.uniform_list_second.{_,0,0} (F := F) hn hr).1
  intro U hu
  obtain ⟨l, hlist⟩ := stable_factors_at_isogeny hn hf hr hu
  have hlines : Outside (fun b => ∀ J ∈ l, Irreducible J → FullRank J →
      J ∣ pull U F → StableAlong J b → Irreducible (core (spec b J))) := by
    apply Outside.list
    intro J _
    by_cases hJ : Irreducible J ∧ FullRank J ∧ J ∣ pull U F
    · have h := hs.factor hu hf hJ.1 hJ.2.2
      exact (h.stable hl hn hJ.1 hJ.2.1).mono fun _ h _ _ _ => h
    exact ⟨∅, fun _ _ hi hr' hd => (hJ ⟨hi, hr', hd⟩).elim⟩
  refine ⟨l, (hlist.and (hlines.descend hu)).mono ?_⟩
  rintro a ⟨ha, h⟩ hL b hb
  have ht := ha hL b hb
  apply ht.induces_iff.mpr
  intro J hj
  obtain ⟨hi, hr', hs'⟩ := ht.factors J hj
  exact h b hb J hj hi hr' ((List.dvd_prod hj).trans ht.source.symm.dvd) hs'

/-- The rational case of Theorem A implies both conclusions for full-rank
equations occurring simply in their absolute norm. -/
theorem theoremA_of_simple_norm (h : TheoremA ℚ n) (hn : 2 ≤ n)
    (hi : Irreducible F) (hr : FullRank F)
    (hs : ¬ F ^ 2 ∣ mapRingHom (Vec n) (algebraMap ℚ K) (rationalNorm F)) :
    Conclusion F := by
  have hfin := SimpleNorm.finite_rule hs (h.line hn) hn hi hr
  exact ⟨hfin.forget, fun _ _ => hfin⟩

/-- For an absolutely irreducible equation it suffices that the
coefficient ratios generate the field of definition. -/
theorem theoremA_of_ratios (h : TheoremA ℚ n) (hn : 2 ≤ n)
    (hi : Irreducible (geometric F)) (hr : FullRank F)
    (hg : Algebra.adjoin ℚ (Set.range fun p : Vec n × Vec n =>
      F.coeff p.1 / F.coeff p.2) = ⊤) : Conclusion F :=
  theoremA_of_simple_norm h hn (irreducible_of_geometric hi) hr (norm_simple_of_ratios hi hg)

end Schinzel
