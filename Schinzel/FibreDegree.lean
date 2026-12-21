module

public import Schinzel.GeometricSections
public import Schinzel.OnePlaceFactor

@[expose] public section

/-!
# Excluding factors of small degree

The lower bound for the discriminant is uniform over the nontorsion
factors. The opposite inequality uses the height of the entire line
specialization, even when the section has coefficients of large height.
-/

namespace Schinzel
open Polynomial Filter Real
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {J : Laurent K n}

theorem fibre_degree_threshold {C : ℕ} {T : ℝ} (hc : 1 ≤ C) (ht : 0 < T) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (d Q : ℕ),
      0 < d → 1 ≤ Q → log N ≤ T * log Q →
      (1 - 1/T) * (d * log N) ≤ d * log d + 2*d*A →
      C * N < d * Q^1000 := by
  have htend : Tendsto (fun N : ℕ => log N / T) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const ht
  filter_upwards [eventually_gt_atTop 0,
    htend.eventually (eventually_gt_atTop (log C + 2*A))] with N hn hlarge
  intro d Q hd hq hl hdis
  by_contra! hle
  have hd' : 0 < (d:ℝ) := by positivity
  have hq' : 1 ≤ (Q:ℝ) := by exact_mod_cast hq
  have hq0 := log_nonneg hq'
  have hcomp := log_le_log (by positivity : 0 < (d:ℝ) * Q^1000)
    (by exact_mod_cast hle : (d:ℝ) * Q^1000 ≤ (C:ℝ) * N)
  rw [log_mul (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity)] at hcomp
  have hd1 : log N - log N / T ≤ log d + 2*A := by
    apply le_of_mul_le_mul_left _ hd'
    convert hdis using 1 <;> ring
  have he : log N / T ≤ log Q := (div_le_iff₀ ht).mpr (by rwa [mul_comm])
  change log C + 2*A < log N / T at hlarge
  push_cast at hcomp
  linarith

/-- Uniformly in the modulus Q, no irreducible divisor of the core
has degree at most C N / Q^1000. -/
theorem LineDiscriminants.degree {C : ℕ} {T : ℝ} (hr : 2 ≤ n)
    (hc : 1 ≤ C) (ht : 0 < T) (hj : J ≠ 0) (hd : LineDiscriminants J) :
    Outside (fun a => coordGcd a = 1 → StableAlong J a →
      ∀ (P H : K[X]) (Q : ℕ), Associated (spec a J) P.toLaurent →
      Irreducible H → H.coeff 0 ≠ 0 → H.toLaurent ∣ core (spec a J) →
      1 ≤ Q → log (radius a) ≤ T * log Q →
      C * radius a < H.natDegree * Q^1000) := by
  obtain ⟨A,_,hA⟩ := spec_coefficientHeight_bound J
  have hn : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj⟩
  refine (hn.and ((outside_radius hr (fibre_degree_threshold hc ht A)).and
    (hd (1/T) (by positivity)))).mono ?_
  rintro a ⟨ha,hN,hD⟩ hg hs P H Q hp hi h0 hdv hq hlog
  have hp0 : P ≠ 0 := fun e => ha (hp.eq_zero_iff.mpr (by rw [e, map_zero]))
  have hdiv := (RankOne.toLaurent_dvd_iff h0).mp
    (hdv.trans ((isCore_core ha).dvd.trans hp.dvd))
  have hdg := hi.natDegree_pos
  refine hN _ _ hdg hq hlog ((hD hg hs H hi h0 hdv).trans ?_)
  refine (discriminantHeight_le_factor hp0 hdiv hi.separable h0 hdg).trans ?_
  gcongr
  exact hA _ _ hp hp0

end Schinzel
