module

public import Schinzel.SmallPowers
public import Schinzel.TransferRelations

@[expose] public section

/-!
# Removing the common divisor of a specialization direction

We keep the primitive polynomial fixed while rescaling the direction.
The core commutes with this substitution up to units. Capelli's criterion
therefore reduces an arbitrary scale to the primitive case, the primes up
to the root bound, and the extra test at four. Each tested scale divides
the original scale, so stability descends to every test.
-/

namespace Schinzel

open Polynomial

variable {K : Type*} [Field K] {n : ℕ} {J : Laurent K n} {a : Vec n}
  {f : K[X]} {g M : ℕ}

/-- A full-rank sublattice containing a smaller multiple contains every
multiple of it. Thus stability descends along divisors of a scale. -/
theorem StableAlong.of_dvd {t : ℕ} (hs : StableAlong J ((g : ℤ) • a)) (hd : t ∣ g) :
    StableAlong J ((t : ℤ) • a) := by
  intro V hv ht
  apply hs V hv
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.cast_mul, mul_comm, mul_smul]
  exact V.mulVecLin.range.smul_mem _ ht

/-- Away from `X`, localization reflects irreducibility as well as
preserving it. -/
theorem RankOne.toLaurent_irreducible_iff (hc : f.coeff 0 ≠ 0) :
    Irreducible (toLaurent f) ↔ Irreducible f := by
  refine ⟨fun h ↦ ⟨fun hu ↦ h.not_isUnit (hu.map _), ?_⟩,
    fun h ↦ RankOne.toLaurent_irreducible h hc⟩
  intro p q he
  have reflect (r : K[X]) (hd : r ∣ f) (hu : IsUnit (toLaurent r)) : IsUnit r := by
    have hr : r.coeff 0 ≠ 0 := fun hz ↦ hc (X_dvd_iff.mp ((X_dvd_iff.mpr hz).trans hd))
    exact isUnit_iff_dvd_one.mpr ((RankOne.toLaurent_dvd_iff hr).mp hu.dvd)
  have hi := h.isUnit_or_isUnit ((congrArg toLaurent he).trans (map_mul _ _ _))
  exact hi.imp (reflect p (he.symm ▸ dvd_mul_right ..)) (reflect q (he.symm ▸ dvd_mul_left ..))

/-- On a ray, testing the core is equivalent to testing the corresponding
ordinary polynomial after power substitution. -/
theorem scaled_core_iff_expand (hn : spec a J ≠ 0)
    (ha : Associated (core (spec a J)) (toLaurent f)) (hc : f.coeff 0 ≠ 0)
    (hg : 0 < g) :
    Irreducible (core (spec ((g : ℤ) • a) J)) ↔ Irreducible (expand K g f) := by
  have hm := ha.map (RankOne.power (g : ℤ))
  rw [RankOne.power_nat] at hm
  have h0 : (expand K g f).coeff 0 ≠ 0 := by rwa [RankOne.expand_constant hg]
  rw [irreducible_core_spec_smul_iff hn (Int.natCast_ne_zero.mpr hg.ne'),
    ← RankOne.toLaurent_irreducible_iff h0]
  exact ⟨hm.irreducible, hm.symm.irreducible⟩

/-- Only the primitive, prime and quartic tests among small divisors are
needed. The converse follows from divisibility of the exponents. -/
theorem scaled_core_iff_small (hn : spec a J ≠ 0)
    (ha : Associated (core (spec a J)) (toLaurent f)) (hc : f.coeff 0 ≠ 0)
    (hb : RootBound f M) (hM : 4 ≤ M) (hg : 0 < g) :
    Irreducible (core (spec ((g : ℤ) • a) J)) ↔
      ∀ t : ℕ, t ∣ g → t ≤ M → (t = 1 ∨ t.Prime ∨ t = 4) →
        Irreducible (core (spec ((t : ℤ) • a) J)) := by
  have htest (t : ℕ) (hd : t ∣ g) :=
    scaled_core_iff_expand hn ha hc (Nat.pos_of_dvd_of_pos hd hg)
  rw [scaled_core_iff_expand hn ha hc hg]
  constructor
  · intro hi t hd _ _
    exact (htest t hd).mpr (irreducible_expand_of_dvd hd hi)
  · intro h
    have hf : Irreducible f := by
      simpa using (htest 1 (one_dvd _)).mp (h 1 (one_dvd _) (by omega) (Or.inl rfl))
    refine irreducible_expand_of_tests hf hg ?_ ?_
    · intro p hp hd
      rcases le_or_gt p M with hle | hgt
      · exact (htest _ hd).mp (h _ hd hle (Or.inr (Or.inl hp)))
      · exact hb.prime_test hf hp hgt
    · intro hd
      exact (htest _ hd).mp (h _ hd hM (Or.inr (Or.inr rfl)))

/-- A direct power test phrased only in terms of specialized cores. -/
theorem scaled_of_small_cores (hn : spec a J ≠ 0)
    (ha : Associated (core (spec a J)) (toLaurent f)) (hc : f.coeff 0 ≠ 0)
    (hb : RootBound f M) (hM : 4 ≤ M) (hg : 0 < g)
    (ht : ∀ t : ℕ, t ∣ g → t ≤ M → (t = 1 ∨ t.Prime ∨ t = 4) →
      Irreducible (core (spec ((t : ℤ) • a) J))) :
    Irreducible (core (spec ((g : ℤ) • a) J)) :=
  (scaled_core_iff_small hn ha hc hb hM hg).mpr ht

/-- For a stable direction the small-divisor statement can itself be
conditional on stability. The test scales inherit the same bound on short
relations as the original direction. -/
theorem scaled_of_small_stable {N : ℕ} (hn : spec a J ≠ 0)
    (ha : Associated (core (spec a J)) (toLaurent f)) (hc : f.coeff 0 ≠ 0)
    (hb : RootBound f M) (hM : 4 ≤ M) (hg : 0 < g)
    (hs : StableAlong J ((g : ℤ) • a)) (hrel : NoShortRelation N ((g : ℤ) • a))
    (ht : ∀ t : ℕ, t ∣ g → t ≤ M → (t = 1 ∨ t.Prime ∨ t = 4) →
      StableAlong J ((t : ℤ) • a) → NoShortRelation N ((t : ℤ) • a) →
      Irreducible (core (spec ((t : ℤ) • a) J))) :
    Irreducible (core (spec ((g : ℤ) • a) J)) := by
  apply scaled_of_small_cores hn ha hc hb hM hg
  intro t hd hle hcase
  refine ht t hd hle hcase (hs.of_dvd hd) ?_
  have ht0 := Nat.pos_of_dvd_of_pos hd hg
  rw [noShortRelation_smul_iff a (Int.natCast_ne_zero.mpr ht0.ne')]
  exact (noShortRelation_smul_iff a (Int.natCast_ne_zero.mpr hg.ne')).mp hrel

/-- A fixed irreducible core has an ordinary representative and a finite
root bound. No estimate uniform in the direction is asserted here. -/
theorem exists_core_rootBound [NumberField K] (hn : spec a J ≠ 0)
    (hi : Irreducible (core (spec a J))) :
    ∃ (f : K[X]) (M : ℕ), Associated (core (spec a J)) (toLaurent f) ∧
      f.coeff 0 ≠ 0 ∧ RootBound f M ∧ 4 ≤ M := by
  obtain ⟨f, hf, hc, ha⟩ := RankOne.ordinary_representative hi
  have ht : RankOne.NonTorsion f := by
    apply RankOne.ordinary_nontorsion ha
    intro m hm
    cases m with
    | zero => exact (Nat.lt_irrefl _ hm).elim
    | succ j =>
      intro hd
      exact hi.not_isUnit (((isCore_core hn).free j).isUnit_of_dvd hd)
  obtain ⟨M, hM, hb⟩ := exists_rootBound hf hc ht
  exact ⟨f, M, ha, hc, hb, hM⟩

/-- For each fixed base direction with irreducible core, Northcott gives
a finite cutoff valid for every multiple. This statement is pointwise in
`a` and imposes no uniformity on the size of `M`. -/
theorem finite_core_test [NumberField K] (hn : spec a J ≠ 0)
    (hi : Irreducible (core (spec a J))) :
    ∃ M : ℕ, 4 ≤ M ∧ ∀ g : ℕ, 0 < g →
      (Irreducible (core (spec ((g : ℤ) • a) J)) ↔
        ∀ t : ℕ, t ∣ g → t ≤ M → (t = 1 ∨ t.Prime ∨ t = 4) →
          Irreducible (core (spec ((t : ℤ) • a) J))) := by
  obtain ⟨f, M, ha, hc, hb, hM⟩ := exists_core_rootBound hn hi
  exact ⟨M, hM, fun _ hg ↦ scaled_core_iff_small hn ha hc hb hM hg⟩

/-- Split off the common coordinate divisor of a nonzero vector. -/
theorem primitive_decomposition (ha : a ≠ 0) :
    0 < coordGcd a ∧ ∃ b : Vec n, coordGcd b = 1 ∧ a = (coordGcd a : ℤ) • b :=
  ⟨coordGcd_pos ha, primitivePart a, primitivePart_coprime ha,
    (coordGcd_smul_primitivePart a).symm⟩

/-- A finite exceptional set of rational hyperplanes is insensitive to
multiplication of the direction by a nonzero integer. -/
theorem generic_smul_iff {s : Finset (Vec n)} {z : ℤ} (hz : z ≠ 0) :
    Generic s (z • a) ↔ Generic s a := by
  unfold Generic
  simp only [dotProduct_smul, smul_ne_zero_iff_right hz]

/-- The restricted line problem for primitive directions. A cutoff may
depend on the direction, but it must bound prime divisibilities in the
root field. Only stable multiples of the indicated shapes are tested. -/
def PrimitiveScaleTests (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ J : Laurent K n, Irreducible J → FullRank J →
    Outside (fun a ↦ coordGcd a = 1 → StableAlong J a →
      ∃ (f : K[X]) (M : ℕ), Associated (core (spec a J)) (toLaurent f) ∧
        f.coeff 0 ≠ 0 ∧ RootBound f M ∧ 4 ≤ M ∧
        ∀ t : ℕ, t ≤ M → (t = 1 ∨ t.Prime ∨ t = 4) → StableAlong J ((t : ℤ) • a) →
          Irreducible (core (spec ((t : ℤ) • a) J)))

/-- The restricted tests suffice for all directions, including those with
arbitrarily large common divisor. -/
theorem PrimitiveScaleTests.line (hn : 0 < n) (h : PrimitiveScaleTests K n) :
    LineTheorem K n := by
  intro J hj hr
  obtain ⟨S, hs⟩ := h J hj hr
  let v : Vec n := fun _ ↦ 1
  have hv : v ≠ 0 := fun he ↦ one_ne_zero (congrFun he ⟨0, hn⟩)
  refine ⟨insert v (S ∪ collisionSet J), fun a ha hst ↦ ?_⟩
  have ha0 : a ≠ 0 := by
    intro he
    apply ha v (Finset.mem_insert_self ..) hv
    rw [he, dotProduct_zero]
  obtain ⟨hg, b, hb, he⟩ := primitive_decomposition ha0
  rw [he] at hst ⊢
  have hgb := (generic_smul_iff (a := b) (s := S ∪ collisionSet J)
    (Int.natCast_ne_zero.mpr hg.ne')).mp
      (by rw [← he]; exact fun _ hw ↦ ha _ (Finset.mem_insert_of_mem hw))
  have hsb : StableAlong J b := by simpa using hst.of_dvd (one_dvd _)
  obtain ⟨f, M, hfa, hc, hM, hm, ht⟩ :=
    hs b (fun w hw ↦ hgb w (Finset.mem_union_left _ hw)) hb hsb
  have hne := spec_ne_zero (a := b) hj.ne_zero
    (fun w hw ↦ hgb w (Finset.mem_union_right _ hw))
  exact scaled_of_small_cores hne hfa hc hM hm hg
    (fun t hd hle hcase ↦ ht t hle hcase (hst.of_dvd hd))

/-- Over a number field the reduction is an equivalence. The reverse
direction uses Northcott for each primitive equation separately. -/
theorem lineTheorem_iff_primitiveScaleTests [NumberField K] (hn : 0 < n) :
    LineTheorem K n ↔ PrimitiveScaleTests K n := by
  refine ⟨?_, PrimitiveScaleTests.line hn⟩
  intro h J hj hr
  obtain ⟨S, hs⟩ := h J hj hr
  refine ⟨S ∪ collisionSet J, fun a ha _ hst ↦ ?_⟩
  have hS : Generic S a := fun w hw ↦ ha w (Finset.mem_union_left _ hw)
  have hz := spec_ne_zero (a := a) hj.ne_zero (fun w hw ↦ ha w (Finset.mem_union_right _ hw))
  obtain ⟨f, M, hfa, hc, hb, hM⟩ := exists_core_rootBound hz (hs a hS hst)
  refine ⟨f, M, hfa, hc, hb, hM, fun t _ ht ↦ ?_⟩
  have ht0 : t ≠ 0 := ht.elim (fun he ↦ by omega)
    (fun hor ↦ hor.elim Nat.Prime.ne_zero (fun he ↦ by omega))
  exact hs _ ((generic_smul_iff (Int.natCast_ne_zero.mpr ht0)).mpr hS)

end Schinzel
