module

public import Schinzel.PrimitiveLines
public import Schinzel.GenericIrreducibility
public import Schinzel.RootNorm
public import Schinzel.SpecEndpoints
public import Schinzel.EndRatio

@[expose] public section

/-!
# Uniform prime bounds outside the torsion-ratio case

The norm of a root of an irreducible ordinary representative agrees up
to a root of unity with one of finitely many coefficient ratios of the
original Laurent polynomial. Northcott over the fixed ground field bounds
prime divisibility unless this ratio is itself a root of unity.
-/

noncomputable section
namespace Schinzel
open Polynomial

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {J : Laurent K n}

omit [NumberField K] in
private theorem injective_of_ratio {x y : K} (hx : x ≠ 0) {m : ℕ} (hm : 0 < m)
    (he : y ^ m = x ^ m) (hy : ¬ IsOfFinOrder y) :
    Function.Injective (fun i : ℕ => x ^ i) := by
  let u := Units.mk0 x hx
  have hu : ¬IsOfFinOrder u := by
    intro ht
    obtain ⟨k, hk, hk'⟩ := ht.exists_pow_eq_one
    have h : x ^ k = 1 := by
      have := congrArg Units.val hk'
      rwa [Units.val_pow_eq_pow_val, Units.val_one] at this
    apply hy
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m * k, Nat.mul_pos hm hk, ?_⟩
    rw [pow_mul, he, ← pow_mul, mul_comm, pow_mul, h, one_pow]
  intro i j hij
  apply (injective_pow_iff_not_isOfFinOrder.mpr hu)
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  exact hij

/-- A single cutoff for all collision-free lines whose core has
irreducible ordinary representative of nontorsion endpoint ratio. -/
theorem uniform_of_nontorsion_ratio (hc : 2 ≤ J.coeff.support.card) :
    ∃ M : ℕ, 4 ≤ M ∧ Outside (fun a => ∀ f : K[X], Irreducible f →
      f.coeff 0 ≠ 0 → Associated (core (spec a J)) f.toLaurent →
      ¬IsOfFinOrder (f.coeff 0 / f.leadingCoeff) → RootBound f M) := by
  let s := (J.coeff.support : Set (Vec n))
  let r : Vec n × Vec n → K := fun u => J.coeff u.1 / J.coeff u.2
  have hfin : s.Finite := Finset.finite_toSet _
  obtain ⟨M, hM, h⟩ := rootBound_of_finite_norm_ratios ((hfin.prod hfin).image r)
  refine ⟨M, hM, collisionSet J, ?_⟩
  intro a ha f hf h0 hfa ht
  obtain ⟨g, v, w, hv, hw, _, hg, hs, hv', hw'⟩ := spec_endpoints hc ha
  have hn : J ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨m, hm, he⟩ := core_ratio_pow (spec_ne_zero hn ha) h0 hg hs hfa
  rw [hv', hw'] at he
  have hx : J.coeff v / J.coeff w ≠ 0 :=
    div_ne_zero (Finsupp.mem_support_iff.mp hv) (Finsupp.mem_support_iff.mp hw)
  exact h f hf ⟨_, ⟨(v,w), ⟨hv, hw⟩, rfl⟩, injective_of_ratio hx hm he ht, m, hm, he⟩


/-- Only the case in which the two extreme coefficients differ by a
root of unity requires a further uniform estimate. -/
def TorsionRatioBound (J : Laurent K n) : Prop :=
  ∃ M : ℕ, Outside (fun a => coordGcd a = 1 → StableAlong J a →
    ∀ f : K[X], Irreducible f → f.coeff 0 ≠ 0 →
      Associated (core (spec a J)) f.toLaurent →
      IsOfFinOrder (f.coeff 0 / f.leadingCoeff) → RootBound f M)

theorem uniform_iff_torsion_ratio (hc : 2 ≤ J.coeff.support.card) :
    UniformRootBound J ↔ TorsionRatioBound J := by
  constructor
  · rintro ⟨M, _, h⟩
    exact ⟨M, h.mono fun _ he hg hs f hf h0 ha _ => he hg hs f hf h0 ha⟩
  rintro ⟨M, ht⟩
  obtain ⟨N, hn, hu⟩ := uniform_of_nontorsion_ratio hc
  refine ⟨max M N, hn.trans (le_max_right _ _), (ht.and hu).mono ?_⟩
  rintro a ⟨h₁,h₂⟩ hg hs f hf h0 ha p hp z hz
  by_cases h : IsOfFinOrder (f.coeff 0 / f.leadingCoeff)
  · exact (h₁ hg hs f hf h0 ha h p hp z hz).trans (le_max_left _ _)
  · exact (h₂ f hf h0 ha h p hp z hz).trans (le_max_right _ _)

theorem lineTheorem_iff_primitive_and_torsion (hn : 2 ≤ n) :
    LineTheorem K n ↔ PrimitiveLines K n ∧
      ∀ J : Laurent K n, Irreducible J → FullRank J → TorsionRatioBound J := by
  rw [lineTheorem_iff_uniform hn]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hr => uniform_iff_torsion_ratio (hr.two_terms (by omega))

theorem theoremA_of_primitive_and_torsion
    (hl : ∀ r : ℕ, 2 ≤ r → r ≤ n → PrimitiveLines K r)
    (ht : ∀ r : ℕ, 2 ≤ r → r ≤ n → ∀ J : Laurent K r,
      Irreducible J → FullRank J → TorsionRatioBound J) : TheoremA K n :=
  theoremA_of_lines_only fun r h2 hr =>
    (lineTheorem_iff_primitive_and_torsion h2).mpr ⟨hl r h2 hr, ht r h2 hr⟩

end Schinzel

