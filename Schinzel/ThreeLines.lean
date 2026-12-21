module

public import Schinzel.ThreeZeros
public import Schinzel.PrimitiveReciprocal
public import Schinzel.PrimitiveFactorization

@[expose] public section

/-!
# The nonreciprocal case in three variables

The common-zero theorem separates a nonreciprocal equation from its
reflection on generic lines. In smaller affine rank we remove one
unused variable. Both conjugate reciprocity and the two divisibility
conditions on the norm are compatible with this reduction.
-/

namespace Schinzel
open NumberField AddMonoidAlgebra Matrix
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}

theorem mirror_extend (Q : Laurent K n) : mirror (extend Q) = extend (mirror Q) := by
  induction Q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
  | single v c =>
    simp only [mirror, extend_single, pull_single, vecMul_neg, vecMul_one, map_neg]

theorem laurent_map_extend {L : Type*} [Field L] (φ : K →+* L) (Q : Laurent K n) :
    mapRingHom (Vec (n+1)) φ (extend Q) = extend (mapRingHom (Vec n) φ Q) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom φ (pad n)) Q

theorem starMirror_extend (σ : K ≃+* K) (Q : Laurent K n) :
    starMirror σ (extend Q) = extend (starMirror σ Q) := by
  change mapRingHom _ _ (mirror (extend Q)) = extend (mapRingHom _ _ (mirror Q))
  rw [mirror_extend, laurent_map_extend]

variable [NumberField K]

theorem rationalNorm_extend (Q : Laurent K n) :
    rationalNorm (extend Q) = extend (rationalNorm Q) := by
  apply laurent_map_injective (algebraMap ℚ (AlgebraicClosure K))
  rw [laurent_map_extend, rationalNorm_spec, rationalNorm_spec, map_prod]
  simp only [laurent_map_extend]

theorem NormDisjoint.of_extend {Q : Laurent K n} (h : NormDisjoint (extend Q)) :
    NormDisjoint Q := by
  unfold NormDisjoint at h
  rw [mirror_extend, rationalNorm_extend, rationalNorm_extend,
    laurent_map_extend, laurent_map_extend, ← map_pow] at h
  exact ⟨fun hd => h.1 (map_dvd extend hd), fun hd => h.2 (map_dvd extend hd)⟩

omit [NumberField K] in
private theorem conclusion_three {P : Laurent K 3} (hp : Irreducible P) (ht : NonTorsion P)
    (full : ∀ hr : FullRank P, FiniteRule P (modulus hr))
    (plane : ∀ U : Mat 3, IsUnit U.det → ∀ Q : Laurent K 2,
      Associated P (pull U (extend Q)) → Irreducible Q → NonTorsion Q → Conclusion Q) :
    Conclusion P := by
  refine ⟨?_, fun _ => full⟩
  by_cases hr : FullRank P
  · exact (full hr).forget
  obtain ⟨U, hu, Q, ha⟩ := rank_drop (n := 2) hp.ne_zero hr
  obtain ⟨hi, he⟩ := descend_hypotheses hu ha hp ht
  have hq := plane U hu Q ha (irreducible_extend_iff.mp hi) (nonTorsion_of_extend he)
  exact hq.1.extend.change hu ha

/-- Theorem A for nonreciprocal equations in three variables over a
totally real number field, without an affine-rank restriction. -/
theorem theoremA_three_nonreciprocal [IsTotallyReal K] {P : Laurent K 3}
    (hp : Irreducible P) (ht : NonTorsion P) (hne : ¬Associated P (mirror P)) :
    Conclusion P := by
  apply conclusion_three hp ht
  · exact fun hr => (flipLines_real (by decide)).finite_rule (by decide)
      (commonZeros_three K) hp hr hne
  intro U _ Q ha hi he
  apply theoremA_plane_nonreciprocal hi he
  intro h
  apply hne
  refine ha.trans (Associated.trans ?_ (ha.map mirror).symm)
  rw [mirror_pull, mirror_extend]
  exact (h.map extend).map (pull U)

/-- The conjugate reciprocal version for a CM field. -/
theorem theoremA_three_cm_nonreciprocal [IsCMField K] {P : Laurent K 3}
    (hp : Irreducible P) (ht : NonTorsion P)
    (hne : ¬Associated P (starMirror (IsCMField.complexConj K).toRingEquiv P)) :
    Conclusion P := by
  apply conclusion_three hp ht
  · exact fun hr => Hermitian.finite_rule _ (IsCMField.complexEmbedding_complexConj K)
      (by decide) (commonZeros_three K) hp hr hne
  intro U _ Q ha hi he
  apply theoremA_plane_cm_nonreciprocal hi he
  intro h
  apply hne
  refine ha.trans (Associated.trans ?_ (ha.map (starMirror _)).symm)
  rw [starMirror_pull, starMirror_extend]
  exact (h.map extend).map (pull U)

/-- For arbitrary number fields, the two norm separation conditions
suffice even if the affine rank drops. -/
theorem theoremA_three_normDisjoint {P : Laurent K 3}
    (hp : Irreducible P) (ht : NonTorsion P) (h : NormDisjoint P) : Conclusion P := by
  apply conclusion_three hp ht
  · exact fun hr => h.finite_rule (by decide) (commonZeros_three K) hp hr
  intro U hu Q ha hi he
  apply theoremA_plane_normDisjoint hi he
  apply NormDisjoint.of_extend
  apply h.factor (isUnit_nonsing_inv_det _ hu).ne_zero hp (irreducible_extend_iff.mpr hi)
  have hd := ha.map (pull U⁻¹)
  rw [← pull_mul, mul_nonsing_inv U hu, pull_one] at hd
  exact hd.symm.dvd

/-- Uniform common-zero input for the two affine ranks which remain
after one-variable descent. -/
theorem commonZeros_two_or_three (K : Type*) [Field K] [NumberField K]
    {r : ℕ} (h₂ : 2 ≤ r) (h₃ : r ≤ 3) : CommonZeros K r := by
  rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
  · exact commonZeros_plane K
  · exact commonZeros_three K

/-- In dimensions at most three over a totally real field, the remaining
primitive tests all belong to reciprocal equations. -/
theorem theoremA_three_iff_primitive_reciprocal [IsTotallyReal K] :
    TheoremA K 3 ↔ ∀ r : ℕ, 2 ≤ r → r ≤ 3 →
      ∀ J : Laurent K r, Irreducible J → FullRank J → Associated J (mirror J) →
        Outside (fun a => coordGcd a = 1 → StableAlong J a → Irreducible (core (spec a J))) := by
  rw [theoremA_iff_primitive_ranks]
  refine ⟨fun h r h₂ h₃ J hj hr _ => h r h₂ h₃ J hj hr, ?_⟩
  intro h r h₂ h₃ J hj hr
  by_cases he : Associated J (mirror J)
  · exact h r h₂ h₃ J hj hr he
  · exact ((flipLines_real (by omega : 0 < r)).nonreciprocal h₂
      (commonZeros_two_or_three K h₂ h₃) hj hr he).mono fun _ ha _ => ha

theorem theoremA_three_cm_iff_primitive_reciprocal [IsCMField K] :
    TheoremA K 3 ↔ ∀ r : ℕ, 2 ≤ r → r ≤ 3 →
      ∀ J : Laurent K r, Irreducible J → FullRank J →
        Associated J (starMirror (IsCMField.complexConj K).toRingEquiv J) →
        Outside (fun a => coordGcd a = 1 → StableAlong J a → Irreducible (core (spec a J))) := by
  rw [theoremA_iff_primitive_ranks]
  refine ⟨fun h r h₂ h₃ J hj hr _ => h r h₂ h₃ J hj hr, ?_⟩
  intro h r h₂ h₃ J hj hr
  by_cases he : Associated J (starMirror (IsCMField.complexConj K).toRingEquiv J)
  · exact h r h₂ h₃ J hj hr he
  · exact (Hermitian.nonreciprocal _ (IsCMField.complexEmbedding_complexConj K)
      h₂ (commonZeros_two_or_three K h₂ h₃) hj hr he).mono fun _ ha _ => ha

theorem theoremA_three_iff_primitive_norm :
    TheoremA K 3 ↔ ∀ r : ℕ, 2 ≤ r → r ≤ 3 →
      ∀ J : Laurent K r, Irreducible J → FullRank J → ¬NormDisjoint J →
        Outside (fun a => coordGcd a = 1 → StableAlong J a → Irreducible (core (spec a J))) := by
  rw [theoremA_iff_primitive_ranks]
  refine ⟨fun h r h₂ h₃ J hj hr _ => h r h₂ h₃ J hj hr, ?_⟩
  intro h r h₂ h₃ J hj hr
  by_cases hd : NormDisjoint J
  · exact (hd.stable h₂ (commonZeros_two_or_three K h₂ h₃) hj hr).mono fun _ ha _ => ha
  · exact h r h₂ h₃ J hj hr hd

end Schinzel
