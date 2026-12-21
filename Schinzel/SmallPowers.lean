module

public import Schinzel.PowerTest
public import Schinzel.Capelli
public import Schinzel.CoverCriterion
public import Schinzel.CorePower
public import Mathlib.FieldTheory.KummerPolynomial

@[expose] public section

/-!
# From small substitution exponents to the prime tests in §7.4

The cutoff may depend on the primitive equation. The uniform asymptotic
problem in the manuscript is to make it small enough relative to the
available range of cyclic covers.
-/

noncomputable section
namespace Schinzel
open Polynomial Height
variable {K : Type*} [Field K] {f : K[X]} {M g : ℕ}

/-- Bound on the prime divisibilities of a root inside its own field. -/
def RootBound (f : K[X]) (M : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ z : AdjoinRoot f, z ^ p = AdjoinRoot.root f → p ≤ M

/-- A fixed nontorsion polynomial admits such a bound by Northcott. -/
theorem exists_rootBound [NumberField K] (hf : Irreducible f)
    (hc : f.coeff 0 ≠ 0) (ht : RankOne.NonTorsion f) :
    ∃ M : ℕ, 4 ≤ M ∧ RootBound f M := by
  let _ : Fact (Irreducible f) := ⟨hf⟩
  let _ : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hf.ne_zero).basis
  let _ : NumberField (AdjoinRoot f) := NumberField.of_module_finite K _
  obtain ⟨C, hC⟩ := RankOne.power_ratio (RankOne.root_powers_injective hf hc ht)
  refine ⟨max 4 C, le_max_left _ _, fun p _ z hz => ?_⟩
  exact (show p ≤ C by simpa using hC z p 1 (by decide) (by simpa using hz)).trans
    (le_max_right _ _)

/-- A quantitative version for a varying polynomial. The lower bound is
needed only for elements in the root field having positive height. -/
theorem rootBound_of_height [Fact (Irreducible f)] [NumberField (AdjoinRoot f)]
    {δ : ℝ}
    (hd : 0 < δ) (ha : 0 < logHeight₁ (AdjoinRoot.root f))
    (hu : logHeight₁ (AdjoinRoot.root f) ≤ (M : ℝ) * δ)
    (hl : ∀ z : AdjoinRoot f, 0 < logHeight₁ z → δ ≤ logHeight₁ z) :
    RootBound f M := by
  intro p _ z hz
  have h := congrArg logHeight₁ hz
  rw [logHeight₁_pow] at h
  have hp : 0 < logHeight₁ z := by
    by_contra! hn
    exact ha.not_ge (h ▸ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) p) hn)
  have hle := mul_le_mul_of_nonneg_left (hl z hp) (Nat.cast_nonneg (α := ℝ) p)
  rw [h] at hle
  exact_mod_cast le_of_mul_le_mul_right (hle.trans hu) hd

/-- Primes above the cutoff are automatic by the prime binomial criterion. -/
theorem RootBound.prime_test (h : RootBound f M) (hf : Irreducible f)
    {p : ℕ} (hp : p.Prime) (hM : M < p) : Irreducible (expand K p f) := by
  let _ : Fact (Irreducible f) := ⟨hf⟩
  exact capelli_iff.mpr (irreducible_X_pow_sub_C_of_prime hp
    (fun z hz => hM.not_ge (h p hp z hz)))

/-- The small divisors suffice. The only exceptional composite test has
exponent four. -/
theorem irreducible_expand_of_small (hb : RootBound f M) (hM : 4 ≤ M) (hg : 0 < g)
    (ht : ∀ t : ℕ, 0 < t → t ∣ g → t ≤ M → Irreducible (expand K t f)) :
    Irreducible (expand K g f) := by
  have hf : Irreducible f := by
    simpa using ht 1 (by decide) (one_dvd _) (by omega)
  refine irreducible_expand_of_tests hf hg ?_ (fun h => ht 4 (by decide) h hM)
  intro p hp hd
  rcases le_or_gt p M with h | h
  · exact ht p hp.pos hd h
  · exact hb.prime_test hf hp h

/-- A single finite test for all exponents of a fixed polynomial. -/
theorem finite_power_test [NumberField K] (hf : Irreducible f)
    (hc : f.coeff 0 ≠ 0) (ht : RankOne.NonTorsion f) :
    ∃ M : ℕ, 4 ≤ M ∧ ∀ g : ℕ, 0 < g → (Irreducible (expand K g f) ↔
      ∀ t : ℕ, 0 < t → t ∣ g → t ≤ M → Irreducible (expand K t f)) := by
  obtain ⟨M, hM, hb⟩ := exists_rootBound hf hc ht
  exact ⟨M, hM, fun _ hg => ⟨fun h _ _ hd _ => irreducible_expand_of_dvd hd h,
    irreducible_expand_of_small hb hM hg⟩⟩

/-- Transfer the conclusion from the primitive equation to a scaled line. -/
theorem scaled_of_small_covers {n : ℕ} {J : Laurent K n} {a : Vec n}
    (hn : spec a J ≠ 0) (ha : Associated (core (spec a J)) (toLaurent f))
    (hc : f.coeff 0 ≠ 0) (hb : RootBound f M) (hM : 4 ≤ M) (hg : 0 < g)
    (ht : ∀ t : ℕ, 0 < t → t ∣ g → t ≤ M → Covers (expand K t f)) :
    Irreducible (core (spec ((g : ℤ) • a) J)) := by
  have hi := irreducible_expand_of_small hb hM hg (fun t h d m => (ht t h d m).irreducible)
  have h0 : (expand K g f).coeff 0 ≠ 0 := by
    have h := coeff_expand_mul hg f 0
    rw [zero_mul] at h
    rwa [h]
  have hm := ha.map (RankOne.power (g : ℤ))
  rw [RankOne.power_nat] at hm
  apply (irreducible_core_spec_smul_iff hn (Int.natCast_ne_zero.mpr hg.ne')).mpr
  exact hm.symm.irreducible (RankOne.toLaurent_irreducible hi h0)

end Schinzel
