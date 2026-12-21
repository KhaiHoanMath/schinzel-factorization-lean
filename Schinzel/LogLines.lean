module

public import Schinzel.LogCommon
public import Schinzel.LogRule
public import Schinzel.LogTransfer
public import Schinzel.CMRule
public import Schinzel.NormRule

@[expose] public section

/-!
# Reciprocal separation in the logarithmic range

To use either reciprocal argument it suffices to separate the
nontorsion core from the reflected equation. For the norm argument
there are two equations to avoid, the residual factor of the norm
and the whole reflected norm. Both tests are uniform on the finite
family of pullbacks which determines the prescribed lattice.
-/

namespace Schinzel
open scoped ComplexConjugate
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {F G J : Laurent K n}

private theorem log_stable_of_pair (hf : Irreducible F) (hg : Irreducible G)
    (hne : ¬Associated F G)
    (hc : Outside (fun a => StableAlong F a → (Irreducible (core (spec a F)) ↔
      IsCoprime (core (spec a F)) (core (spec a G))))) :
    LogRange (fun a => StableAlong F a → Irreducible (core (spec a F))) := by
  have hn : Outside (fun a => spec a G ≠ 0) :=
    ⟨collisionSet G, fun _ => spec_ne_zero hg.ne_zero⟩
  have hd : ¬F ∣ G := fun h => hne (hf.associated_of_dvd hg h)
  refine ((hn.and hc).logRange.and (log_coprime hf hd)).mono ?_
  rintro a ⟨⟨ha, he⟩, hcop⟩ hs
  exact (he hs).mpr (hcop.of_isCoprime_of_dvd_right (isCore_core ha).dvd)

/-- The reciprocal argument with logarithmic separation of exponents. -/
theorem FlipLines.log_nonreciprocal (h : FlipLines K n) (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) (hne : ¬Associated J (mirror J)) :
    LogRange (fun a => StableAlong J a → Irreducible (core (spec a J))) :=
  log_stable_of_pair hj (irreducible_mirror hj) hne (h.criterion hn hj hr hne)

theorem FlipLines.log_finite_rule (h : FlipLines K n) (hn : 2 ≤ n)
    (hf : Irreducible F) (hr : FullRank F) (hne : ¬Associated F (mirror F)) :
    LogFiniteRule F (modulus hr) := by
  apply Schinzel.log_finite_rule hn hf hr
  intro U hu J hj hd
  exact h.log_nonreciprocal hn hj (fullRank_factor hu hf hr hj hd)
    (nonreciprocal_factor hu hf hne hj hd)

namespace Hermitian
variable (σ : K ≃+* K) (hσ : ∀ (φ : K →+* ℂ) (x : K), φ (σ x) = conj (φ x))
include hσ

/-- The same criterion using simultaneous complex conjugation. -/
theorem log_nonreciprocal (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) (hne : ¬Associated J (starMirror σ J)) :
    LogRange (fun a => StableAlong J a → Irreducible (core (spec a J))) :=
  log_stable_of_pair hj (irreducible_starMirror σ (involutive_of_embeddings σ hσ) hj)
    hne (criterion σ hσ hn hj hr hne)

theorem log_finite_rule (hn : 2 ≤ n)
    (hf : Irreducible F) (hr : FullRank F) (hne : ¬Associated F (starMirror σ F)) :
    LogFiniteRule F (modulus hr) := by
  apply Schinzel.log_finite_rule hn hf hr
  intro U hu J hj hd
  exact log_nonreciprocal σ hσ hn hj (fullRank_factor hu hf hr hj hd)
    (nonreciprocal_factor σ (involutive_of_embeddings σ hσ) hu hf hne hj hd)

end Hermitian

open NormFlip

/-- Separate the distinguished simple factor of the norm from all
remaining factors and from every inverse conjugate. -/
theorem NormDisjoint.log_stable (h : NormDisjoint F) (hn : 2 ≤ n)
    (hf : Irreducible F) (hr : FullRank F) :
    LogRange (fun a => StableAlong F a → Irreducible (core (spec a F))) := by
  obtain ⟨G, hg⟩ := dvd_rationalNorm F
  have hfg : ¬F ∣ G := fun hd => h.1 (by rw [hg, sq]; exact mul_dvd_mul dvd_rfl hd)
  have hfi : ¬F ∣ mirror (orbit F) := by rw [mirror_orbit]; exact h.2
  have hne : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hf.ne_zero⟩
  have hdiv := (hne.and (outside_core_nonunit hn hf hr)).and (outside_divisor (by omega) F)
  refine (hdiv.logRange.and ((log_coprime hf hfg).and (log_coprime hf hfi))).mono ?_
  rintro a ⟨⟨⟨hp, hu⟩, hd⟩, hc, hi⟩ hs
  rw [spec_mirror, spec_orbit] at hi
  have he : orbit (spec a F) = spec a F * spec a G := by
    rw [← spec_orbit, orbit, hg, map_mul]
  exact NormFlip.irreducible hp hu he hc hi (hd hs)

theorem NormDisjoint.log_finite_rule (h : NormDisjoint F) (hn : 2 ≤ n)
    (hf : Irreducible F) (hr : FullRank F) : LogFiniteRule F (modulus hr) := by
  apply Schinzel.log_finite_rule hn hf hr
  intro U hu J hj hd
  exact (h.factor hu hf hj hd).log_stable hn hj (fullRank_factor hu hf hr hj hd)

end Schinzel
