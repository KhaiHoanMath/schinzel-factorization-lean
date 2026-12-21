module

public import Schinzel.Uniformity
public import Schinzel.ReciprocalDegree
public import Schinzel.ReciprocalFactors
public import Schinzel.StableReciprocal
public import Schinzel.CMRule
public import Schinzel.NormRule

@[expose] public section

/-!
# Primitive directions and reciprocal divisors

A failed primitive specialization over a totally real field admits
a reciprocal irreducible factor of at most half the core degree.
If the equation is nonreciprocal, the proportion can be made arbitrarily
small. In the plane the nonreciprocal case is already settled.
-/

noncomputable section
namespace Schinzel
open Polynomial NumberField
variable {K : Type*} [Field K] {P : LaurentPolynomial K} {n : ℕ} {J : Laurent K n}

/-- A reciprocal factor of degree at most half that of P.
Both degrees are computed after removing Laurent monomial units. -/
def ShortReciprocal (P : LaurentPolynomial K) : Prop :=
  ∃ f q : K[X], f.coeff 0 ≠ 0 ∧ Associated P f.toLaurent ∧
    Irreducible q ∧ q ∣ f ∧ 2 * q.natDegree ≤ f.natDegree ∧ Reciprocal q.toLaurent

theorem not_short_of_irreducible (hp : Irreducible P) : ¬ ShortReciprocal P := by
  rintro ⟨f, q, hc, ha, hq, hd, hsmall, _⟩
  have hf := (RankOne.toLaurent_irreducible_iff hc).mp (ha.irreducible hp)
  have he := natDegree_le_of_dvd (hq.dvd_symm hf hd) hq.ne_zero
  have hh := hq.natDegree_pos
  omega

theorem short_of_reciprocal {f : K[X]} (hc : f.coeff 0 ≠ 0)
    (ha : Associated P f.toLaurent) (hu : ¬IsUnit P) (hs : ReciprocalSplit P)
    (hr : Reciprocal P) (hi : ¬Irreducible P) : ShortReciprocal P := by
  obtain ⟨q, hq, hd, hsmall⟩ := small_ordinary_factor hc (fun h => hu (ha.symm.isUnit h))
    (fun h => hi (ha.symm.irreducible h))
  have hp := ha.ne_zero_iff.mpr (toLaurent_ne_zero.mpr (by rintro rfl; simp at hc))
  exact ⟨f, q, hc, ha, hq, hd, hsmall, all_reciprocal_factors hs hp hr _
    ((_root_.map_dvd toLaurent hd).trans ha.symm.dvd)⟩

variable [NumberField K]

theorem FlipLines.short_criterion (h : FlipLines K n) (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) :
    Outside (fun a => StableAlong J a →
      (Irreducible (core (spec a J)) ↔ ¬ShortReciprocal (core (spec a J)))) := by
  by_cases he : Associated J (mirror J)
  · obtain ⟨_, _, hw⟩ := hr.core_width hn hj
    have hne : Outside (fun a => spec a J ≠ 0) :=
      ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
    refine ((hne.and hw).and ((h J hj hr).and (outside_core_nonunit hn hj hr))).mono ?_
    rintro a ⟨⟨ha, f, hc, hf, _⟩, hs, hu⟩ hst
    have hi := he.map (spec a)
    rw [spec_mirror] at hi
    have hrec := (isCore_core ha).reciprocal_of_reciprocal ha hi
    exact ⟨not_short_of_irreducible, fun hn' => Classical.byContradiction fun h' =>
      hn' (short_of_reciprocal hc hf hu (hs hst) hrec h')⟩
  refine (h.dominant_factor hn hj hr he 1).mono ?_
  intro a hd hs
  refine ⟨not_short_of_irreducible, ?_⟩
  obtain ⟨q, g, hq, hg, hi, _, hrec, ha, hdg⟩ := hd hs
  intro hno
  by_cases hgu : IsUnit g
  · rw [map_mul] at ha
    exact (ha.trans (associated_mul_unit_left _ _ (hgu.map _))).symm.irreducible
      (RankOne.toLaurent_irreducible hi hq)
  have hgn : g ≠ 0 := by rintro rfl; simp at hg
  obtain ⟨r, hr', hdr⟩ := WfDvdMonoid.exists_irreducible_factor hgu hgn
  exfalso
  apply hno
  refine ⟨q * g, r, by rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]; exact mul_ne_zero hq hg, ha, hr',
    hdr.trans (dvd_mul_left ..), ?_, hrec _ (_root_.map_dvd toLaurent hdr)⟩
  rw [natDegree_mul hi.ne_zero hgn]
  have hd' := natDegree_le_of_dvd hdr hgn
  omega

theorem theoremA_all_iff_no_short [IsTotallyReal K] :
    (∀ n : ℕ, TheoremA K n) ↔ ∀ n : ℕ, 2 ≤ n →
      ∀ J : Laurent K n, Irreducible J → FullRank J →
        Outside (fun a => coordGcd a = 1 → StableAlong J a →
          ¬ShortReciprocal (core (spec a J))) := by
  rw [theoremA_all_iff_primitive]
  refine ⟨fun h n hn J hj hr => (h n hn J hj hr).mono fun _ he hg hs =>
    not_short_of_irreducible (he hg hs), ?_⟩
  intro h n hn J hj hr
  have hc := (flipLines_real (by omega : 0 < n)).short_criterion hn hj hr
  exact (hc.and (h n hn J hj hr)).mono fun _ he hg hs => (he.1 hs).mpr (he.2 hg hs)

/-- For every number field we may omit the primitive directions for
equations satisfying both norm separation conditions. -/
theorem theoremA_plane_iff_primitive_norm :
    TheoremA K 2 ↔ ∀ J : Laurent K 2, Irreducible J → FullRank J → ¬NormDisjoint J →
      Outside (fun a => coordGcd a = 1 → StableAlong J a → Irreducible (core (spec a J))) := by
  rw [theoremA_plane_iff_primitive]
  refine ⟨fun h J hj hr _ => h J hj hr, ?_⟩
  intro h J hj hr
  by_cases hd : NormDisjoint J
  · exact (hd.stable le_rfl (commonZeros_plane K) hj hr).mono fun _ h' _ => h'
  · exact h J hj hr hd

theorem theoremA_plane_iff_primitive_reciprocal [IsTotallyReal K] :
    TheoremA K 2 ↔ ∀ J : Laurent K 2, Irreducible J → FullRank J → Associated J (mirror J) →
      Outside (fun a => coordGcd a = 1 → StableAlong J a → Irreducible (core (spec a J))) := by
  rw [theoremA_plane_iff_primitive]
  refine ⟨fun h J hj hr _ => h J hj hr, ?_⟩
  intro h J hj hr
  by_cases he : Associated J (mirror J)
  · exact h J hj hr he
  · exact ((flipLines_real (by decide)).nonreciprocal le_rfl
      (commonZeros_plane K) hj hr he).mono fun _ h' _ => h'

theorem theoremA_plane_cm_iff_primitive_reciprocal [IsCMField K] :
    TheoremA K 2 ↔ ∀ J : Laurent K 2, Irreducible J → FullRank J →
      Associated J (starMirror (IsCMField.complexConj K).toRingEquiv J) →
        Outside (fun a => coordGcd a = 1 → StableAlong J a → Irreducible (core (spec a J))) := by
  rw [theoremA_plane_iff_primitive]
  refine ⟨fun h J hj hr _ => h J hj hr, ?_⟩
  intro h J hj hr
  by_cases he : Associated J (starMirror (IsCMField.complexConj K).toRingEquiv J)
  · exact h J hj hr he
  · exact (Hermitian.nonreciprocal _ (IsCMField.complexEmbedding_complexConj K)
      le_rfl (commonZeros_plane K) hj hr he).mono fun _ h' _ => h'

end Schinzel
