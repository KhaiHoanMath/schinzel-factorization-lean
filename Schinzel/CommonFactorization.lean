module

public import Schinzel.CommonAllRanks
public import Schinzel.ThreeLines

@[expose] public section

/-!
# The nonreciprocal part of Theorem A in all dimensions

The reflection argument treats full-rank equations. A coordinate
change splits off a redundant variable when affine rank drops.
-/
namespace Schinzel
open NumberField Matrix
open scoped Matrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private theorem dimension_induction (Q : ∀ r, Laurent K r → Prop)
    (top : ∀ r, 2 ≤ r → ∀ F : Laurent K r, Irreducible F → NonTorsion F →
      Q r F → ∀ h : FullRank F, FiniteRule F (modulus h))
    (down : ∀ r, ∀ F : Laurent K (r+1), Irreducible F → Q (r+1) F →
      ∀ U : Mat (r+1), IsUnit U.det → ∀ G : Laurent K r,
        Associated F (pull U (extend G)) → Irreducible G → Q r G)
    {F : Laurent K n} (hi : Irreducible F) (ht : NonTorsion F) (hq : Q n F) :
    Conclusion F := by
  induction n with
  | zero => exact (not_irreducible_zero_dim F hi).elim
  | succ r ih =>
    by_cases he : r = 0
    · subst r
      exact theoremA_one K F hi ht
    have h := top _ (by omega : 2 ≤ r+1) F hi ht hq
    refine ⟨?_,fun _ => h⟩
    by_cases hr : FullRank F
    · exact (h hr).forget
    obtain ⟨U,hu,G,ha⟩ := rank_drop hi.ne_zero hr
    obtain ⟨hir,he'⟩ := descend_hypotheses hu ha hi ht
    have hg := irreducible_extend_iff.mp hir
    have hc := ih hg (nonTorsion_of_extend he') (down _ _ hi hq U hu G ha hg)
    exact hc.1.extend.change hu ha

/-- The two assertions of Theorem A for nonreciprocal equations over
a totally real field. -/
theorem theoremA_nonreciprocal [IsTotallyReal K] {F : Laurent K n}
    (hi : Irreducible F) (ht : NonTorsion F) (he : ¬ Associated F (mirror F)) :
    Conclusion F := by
  refine dimension_induction (K := K) (fun _ P => ¬ Associated P (mirror P)) ?_ ?_ hi ht he
  · exact fun r hr P hp _ h hrank => (flipLines_real (by omega : 0 < r)).finite_rule
      hr (commonZeros_all K r) hp hrank h
  · intro r P _ h U _ G ha _ hm
    apply h
    refine ha.trans (Associated.trans ?_ (ha.map mirror).symm)
    rw [mirror_pull, mirror_extend]
    exact (hm.map extend).map (pull U)

/-- For CM fields use reflection followed by complex conjugation. -/
theorem theoremA_cm_nonreciprocal [IsCMField K] {F : Laurent K n}
    (hi : Irreducible F) (ht : NonTorsion F)
    (he : ¬ Associated F (starMirror (IsCMField.complexConj K).toRingEquiv F)) :
    Conclusion F := by
  refine dimension_induction (K := K)
    (fun _ P => ¬ Associated P (starMirror (IsCMField.complexConj K).toRingEquiv P))
    ?_ ?_ hi ht he
  · exact fun r hr P hp _ h hrank =>
      Hermitian.finite_rule _ (IsCMField.complexEmbedding_complexConj K)
        hr (commonZeros_all K r) hp hrank h
  · intro r P _ h U _ G ha _ hm
    apply h
    refine ha.trans (Associated.trans ?_ (ha.map (starMirror _)).symm)
    rw [starMirror_pull, starMirror_extend]
    exact (hm.map extend).map (pull U)

/-- Over an arbitrary number field the two rational norm conditions
suffice, again with no rank or size restriction. -/
theorem theoremA_normDisjoint {F : Laurent K n}
    (hi : Irreducible F) (ht : NonTorsion F) (hd : NormDisjoint F) :
    Conclusion F := by
  refine dimension_induction (K := K) (fun _ P => NormDisjoint P) ?_ ?_ hi ht hd
  · exact fun r hr P hp _ h hrank => h.finite_rule hr (commonZeros_all K r) hp hrank
  · intro r P hp h U hu G ha hg
    apply NormDisjoint.of_extend
    apply h.factor (isUnit_nonsing_inv_det _ hu).ne_zero hp (irreducible_extend_iff.mpr hg)
    have hv := ha.map (pull U⁻¹)
    rw [← pull_mul, mul_nonsing_inv U hu, pull_one] at hv
    exact hv.symm.dvd

theorem theoremA_iff_primitive_reciprocal [IsTotallyReal K] :
    TheoremA K n ↔ ∀ r : ℕ, 2 ≤ r → r ≤ n →
      ∀ J : Laurent K r, Irreducible J → FullRank J → Associated J (mirror J) →
        Outside (fun a => coordGcd a = 1 → StableAlong J a → Irreducible (core (spec a J))) := by
  rw [theoremA_iff_primitive_ranks]
  refine ⟨fun h r h₂ h₃ J hj hr _ => h r h₂ h₃ J hj hr, ?_⟩
  intro h r h₂ h₃ J hj hr
  by_cases he : Associated J (mirror J)
  · exact h r h₂ h₃ J hj hr he
  · exact ((flipLines_real (by omega : 0 < r)).nonreciprocal h₂
      (commonZeros_all K r) hj hr he).mono fun _ ha _ => ha

end Schinzel
