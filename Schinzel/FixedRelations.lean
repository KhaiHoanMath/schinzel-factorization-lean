module

public import Schinzel.NormDisjoint
public import Schinzel.RankOneLaurent
public import Schinzel.ChartFamilies

@[expose] public section

/-!
# Fixed relations on a proper subset of the support

The common-zero hypothesis excludes any given second relation supported on
a proper subset of the support of an irreducible equation. Taking the finite
union over its proper subsums gives minimality without a degree restriction.
The exceptional hyperplanes in the first result may depend on the chosen
coefficients.
-/

namespace Schinzel
open AddMonoidAlgebra LaurentPolynomial
open scoped Polynomial Classical

variable {K : Type*} [Field K] {n : ℕ} {F G : Laurent K n}

/-- A fixed independent equation cannot vanish at a nontorsion factor. -/
theorem CommonZeros.no_common (hz : CommonZeros K n) (hi : Irreducible F)
    (hg : ¬ F ∣ G) :
    Outside (fun a => ∀ (p : K[X]), Irreducible p → p.coeff 0 ≠ 0 →
      RankOne.NonTorsion p → p.toLaurent ∣ spec a F → ¬ p.toLaurent ∣ spec a G) := by
  have hne : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hi.ne_zero⟩
  refine (hne.and (hz.coprime hi hg)).mono ?_
  rintro a ⟨ha, hc⟩ p hpi hp ht hd hd'
  have hf : TorsionFreePart p.toLaurent := by
    intro j
    have h := ((hpi.isCoprime_or_dvd _).resolve_right
      (ht (j + 1) (Nat.succ_pos j))).map Polynomial.toLaurent
    rw [map_sub, Polynomial.toLaurent_X_pow, map_one] at h
    exact h
  exact (RankOne.toLaurent_irreducible hpi hp).not_isUnit
    (hc.isUnit_of_dvd' ((isCore_core ha).greatest hf hd) hd')

/-- A fixed nonzero relation on a proper subset of the support is
excluded off a finite union of hyperplanes. -/
theorem fixed_independence (hz : CommonZeros K n) (hi : Irreducible F)
    (t : Finset (Vec n)) (ht : t ⊂ F.coeff.support) (c : Vec n → K)
    (hc : ∃ i ∈ t, c i ≠ 0) :
    Outside (fun a => ∀ (p : K[X]) [Fact (Irreducible p)] (hp : p.coeff 0 ≠ 0),
      RankOne.NonTorsion p → p.toLaurent ∣ spec a F →
      (∑ i ∈ t, algebraMap K (AdjoinRoot p) (c i) *
        ((rootUnit p hp).val ^ line a i)) ≠ 0) := by
  let G : Laurent K n := ∑ v ∈ t, single v (c v)
  have hcoeff (v : Vec n) : G.coeff v = if v ∈ t then c v else 0 := by
    unfold G
    rw [coeff_sum, Finsupp.finsetSum_apply]
    simp only [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  have hg : ¬ F ∣ G := by
    have hs : G.coeff.support ⊆ F.coeff.support := by
      intro v hv
      apply ht.1
      by_contra hn
      exact Finsupp.mem_support_iff.mp hv ((hcoeff v).trans (ite_eq_right hn))
    rintro ⟨H, he⟩
    obtain ⟨b, rfl⟩ := scalar_of_support_subset (Q := H) hi.ne_zero (by rw [← he]; exact hs)
    have h (v : Vec n) : F.coeff v * b = if v ∈ t then c v else 0 := by
      rw [← hcoeff, he, coeff_mul_single_zero]
    obtain ⟨v, hv, hv'⟩ := hc
    have hb : b ≠ 0 := fun h0 => hv' (by simpa [h0, hv] using (h v).symm)
    obtain ⟨w, hw, hwt⟩ := Finset.exists_of_ssubset ht
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hw) hb ((h w).trans (ite_eq_right hwt))
  refine (hz.no_common hi hg).mono ?_
  intro a ha p hp' hp htors hd he
  apply ha p hp'.out hp htors hd
  rw [← lineEvalPoly_eq_zero_iff hp]
  unfold G
  rw [map_sum, ← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  change eval₂ (algebraMap K (AdjoinRoot p)) (rootUnit p hp) (spec a (single i (c i))) = _
  rw [spec_single, single_eq_C_mul_T, eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
  rfl

/-- The support itself is a minimal vanishing sum at every nontorsion
factor on a generic line, simultaneously for all such factors. -/
theorem minimal_sum_of_common (hz : CommonZeros K n) (hi : Irreducible F) :
    Outside (fun a => ∀ (p : K[X]) [Fact (Irreducible p)] (hp : p.coeff 0 ≠ 0),
      RankOne.NonTorsion p → p.toLaurent ∣ spec a F →
      MinimalSum (blockTerms F a p hp) F.coeff.support) := by
  let S := F.coeff.support.powerset.filter fun t => t ⊂ F.coeff.support ∧ t.Nonempty
  have hcut : Outside (fun a => ∀ t ∈ S,
      ∀ (p : K[X]) [Fact (Irreducible p)] (hp : p.coeff 0 ≠ 0),
      RankOne.NonTorsion p → p.toLaurent ∣ spec a F →
      (∑ i ∈ t, blockTerms F a p hp i) ≠ 0) := by
    apply Outside.all
    intro t ht
    obtain ⟨_, h, v, hv⟩ := Finset.mem_filter.mp ht
    exact fixed_independence hz hi t h F.coeff
      ⟨v, hv, Finsupp.mem_support_iff.mp (h.1 hv)⟩
  refine hcut.mono ?_
  intro a ha p _ hp ht hd
  refine ⟨Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hi.ne_zero),
    sum_blockTerms F a p hp hd, ?_⟩
  intro t h h'
  exact ha t (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1, h, h'⟩) p hp ht hd

end Schinzel
