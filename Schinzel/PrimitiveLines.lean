module

public import Schinzel.LineScaling
public import Schinzel.StableResidue
public import Schinzel.Reduction

@[expose] public section

/-!
# Primitive directions and the uniform prime obstruction

A fixed multiple can be absorbed into the Laurent polynomial. Thus the
primitive problem already controls every bounded collection of multiples,
including the exceptional quartic test. What is left is the possibility
that the primitive root is a p-th power in its own field for unbounded p.
Conversely, on a stable primitive line the full line theorem would imply
that every such p divides the second Smith invariant.
-/

noncomputable section
namespace Schinzel
open Polynomial Matrix
open scoped Matrix
variable {K : Type*} [Field K] {n : ℕ} {J : Laurent K n} {a : Vec n}

theorem StableAlong.pullback {U : Mat n} (hs : StableAlong J (U *ᵥ a))
    (hU : U.det ≠ 0) : StableAlong (pull U J) a := by
  intro V hV hb
  rw [← pull_mul]
  apply hs (U * V) (by rw [Matrix.det_mul]; exact mul_ne_zero hU hV)
  obtain ⟨b, hb⟩ := hb
  exact ⟨b, by change (U * V) *ᵥ b = _; rw [← mulVec_mulVec]; exact congrArg U.mulVec hb⟩

/-- The stable-line assertion restricted to primitive directions. -/
def PrimitiveLines (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ J : Laurent K n, Irreducible J → FullRank J →
    Outside (fun a => coordGcd a = 1 → StableAlong J a → Irreducible (core (spec a J)))

theorem PrimitiveLines.fixed_scale (h : PrimitiveLines K n) (hr : FullRank J)
    {t : ℕ} (ht : 0 < t) :
    Outside (fun a => coordGcd a = 1 → StableAlong J ((t : ℤ) • a) →
      Irreducible (core (spec ((t : ℤ) • a) J))) := by
  let U := (t : ℤ) • (1 : Mat n)
  have hu : U.det ≠ 0 := by
    unfold U
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Int.natCast_ne_zero.mpr ht.ne')
  suffices Outside (fun a => coordGcd a = 1 → StableAlong J (U *ᵥ a) →
      Irreducible (core (spec (U *ᵥ a) J))) by
    simpa only [U, smul_mulVec, one_mulVec] using this
  by_cases hi : Irreducible (pull U J)
  · refine (h _ hi (hr.pull hu)).mono ?_
    intro a he ha hs
    rw [← spec_pull]
    exact he ha (hs.pullback hu)
  · exact ⟨∅, fun a _ _ hs => (hi (hs U hu ⟨a, rfl⟩)).elim⟩


/-- Primitive irreducibility gives a common exceptional set for every
fixed finite range of scales. -/
theorem PrimitiveLines.bounded (h : PrimitiveLines K n) (hr : FullRank J) (M : ℕ) :
    Outside (fun a => ∀ t ∈ Finset.Icc 1 M, coordGcd a = 1 →
      StableAlong J ((t : ℤ) • a) → Irreducible (core (spec ((t : ℤ) • a) J))) := by
  apply Outside.all
  exact fun _ ht => h.fixed_scale hr (Finset.mem_Icc.mp ht).1

variable [NumberField K]

/-- A sharp necessary condition on a stable ray. The prime divisibilities
of any root inside its root field are supported on the modulus. -/
theorem root_prime_dvd_modulus (hj : Irreducible J) (hr : FullRank J)
    (hn : spec a J ≠ 0) (hs : StableAlong J a)
    (hl : ∀ t : ℕ, 0 < t → StableAlong J ((t : ℤ) • a) →
      Irreducible (core (spec ((t : ℤ) • a) J))) {f : K[X]}
    (ha : Associated (core (spec a J)) f.toLaurent) (hc : f.coeff 0 ≠ 0)
    {p : ℕ} (hp : p.Prime) {z : AdjoinRoot f} (hz : z ^ p = AdjoinRoot.root f) :
    p ∣ modulus hr := by
  by_contra hd
  have hst := (stableAlong_smul_coprime hj hr (hp.coprime_iff_not_dvd.mpr hd)).mpr hs
  have h := (scaled_core_iff_expand hn ha hc hp.pos).mp (hl p hp.pos hst)
  obtain ⟨hf, hb⟩ := capelli_expand_iff.mp h
  let _ : Fact (Irreducible f) := ⟨hf⟩
  exact (binomial_power_criterion hp.pos |>.mp hb).1 p hp dvd_rfl z hz

/-- The extra hypothesis that permits unbounded scaling. Here the
bound may depend on the Laurent equation, but is uniform in the line. -/
def UniformRootBound (J : Laurent K n) : Prop :=
  ∃ M : ℕ, 4 ≤ M ∧ Outside (fun a => coordGcd a = 1 → StableAlong J a →
    ∀ f : K[X], Irreducible f → f.coeff 0 ≠ 0 →
      Associated (core (spec a J)) f.toLaurent → RootBound f M)

theorem LineTheorem.uniform (h : LineTheorem K n) (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) : UniformRootBound J := by
  have he := (Smith.uniform_list_second.{_,0,0} (F := J) hn hr).1
  obtain ⟨S, hS⟩ := h J hj hr
  refine ⟨max 4 (modulus hr), le_max_left _ _, S ∪ collisionSet J, ?_⟩
  intro a ha _ hs f _ hc hf p hp z hz
  have hg : Generic S a := fun v hv => ha v (Finset.mem_union_left _ hv)
  have hne := spec_ne_zero (a := a) hj.ne_zero
    (fun v hv => ha v (Finset.mem_union_right _ hv))
  have hd := root_prime_dvd_modulus hj hr hne hs
    (fun t ht => hS _ ((generic_smul_iff (Int.natCast_ne_zero.mpr ht.ne')).mpr hg)) hf hc hp hz
  exact (Nat.le_of_dvd he hd).trans (le_max_right _ _)


theorem lineTheorem_iff_uniform (hn : 2 ≤ n) :
    LineTheorem K n ↔ PrimitiveLines K n ∧
      ∀ J : Laurent K n, Irreducible J → FullRank J → UniformRootBound J := by
  constructor
  · intro h
    exact ⟨fun J hj hr => (h J hj hr).mono fun _ h' _ => h',
      fun _ hj hr => h.uniform hn hj hr⟩
  rintro ⟨hl, hu⟩
  apply PrimitiveScaleTests.line (by omega)
  intro J hj hr
  obtain ⟨M, hM, h⟩ := hu J hj hr
  refine ((hl J hj hr).and (h.and (hl.bounded hr M))).mono ?_
  rintro a ⟨hi, hR, ht⟩ ha hs
  obtain ⟨f, hf, hc, hfa⟩ := RankOne.ordinary_representative (hi ha hs)
  refine ⟨f, M, hfa, hc, hR ha hs f hf hc hfa, hM, ?_⟩
  intro t hle hc'
  have hp : 0 < t := by
    rcases hc' with ht|ht|ht
    · omega
    · exact ht.pos
    · omega
  exact ht t (Finset.mem_Icc.mpr ⟨hp, hle⟩) ha

theorem theoremA_of_primitive_tests
    (h : ∀ r : ℕ, 2 ≤ r → r ≤ n → PrimitiveScaleTests K r) : TheoremA K n :=
  theoremA_of_lines_only fun r hr h' => (h r hr h').line (by omega)

end Schinzel

