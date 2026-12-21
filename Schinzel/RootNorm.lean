module

public import Schinzel.SmallPowers
public import Mathlib.RingTheory.Norm.Basic

@[expose] public section

/-!
# A uniform root bound from coefficient ratios

The norm of the tautological root is the ratio of the constant and
leading coefficients, up to sign. If this ratio agrees with one of a
fixed finite set of nontorsion elements up to a root of unity, taking
norms bounds the prime divisibilities already in the ground field.
Neither the order of that root of unity nor the polynomial degree enters
the bound.
-/

namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {f : K[X]} {x : K}

/-- The norm formula without a monicity assumption. -/
theorem norm_adjoinRoot (hf : f ≠ 0) :
    Algebra.norm K (AdjoinRoot.root f) =
      (-1) ^ f.natDegree * (f.coeff 0 / f.leadingCoeff) := by
  rw [← AdjoinRoot.powerBasis_gen hf, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    AdjoinRoot.minpoly_powerBasis_gen hf, AdjoinRoot.powerBasis_dim hf, coeff_mul_C,
    div_eq_mul_inv]

/-- Raising to `2m` removes the sign and the torsion ambiguity at once. -/
theorem norm_root_power {m p : ℕ} (hf : f ≠ 0)
    (he : (f.coeff 0 / f.leadingCoeff) ^ m = x ^ m)
    {z : AdjoinRoot f} (hz : z ^ p = AdjoinRoot.root f) :
    Algebra.norm K z ^ (p * (m * 2)) = x ^ (m * 2) := by
  rw [pow_mul, ← map_pow, hz, norm_adjoinRoot hf, mul_pow]
  have hs : ((-1 : K) ^ f.natDegree) ^ (m * 2) = 1 := by
    rw [← pow_mul, ← mul_assoc, Nat.mul_comm _ 2, pow_mul]
    simp
  rw [hs, one_mul, pow_mul, he, pow_mul]

variable [NumberField K]

/-- One cutoff suffices for all irreducible polynomials whose coefficient
ratio is a fixed nontorsion element times a root of unity. -/
theorem rootBound_of_norm_ratio (hx : Function.Injective (fun n : ℕ ↦ x ^ n)) :
    ∃ M : ℕ, ∀ f : K[X], Irreducible f →
      (∃ m : ℕ, 0 < m ∧ (f.coeff 0 / f.leadingCoeff) ^ m = x ^ m) → RootBound f M := by
  obtain ⟨M, hM⟩ := RankOne.power_ratio hx
  refine ⟨M, ?_⟩
  rintro f hf ⟨m, hm, he⟩ p _ z hz
  have hm' : 0 < m * 2 := Nat.mul_pos hm (by decide)
  exact Nat.le_of_mul_le_mul_right (hM _ _ _ hm' (norm_root_power hf.ne_zero he hz)) hm'

/-- A finite family of nontorsion ratios admits a common cutoff. We take
it at least four to include the exceptional quartic test. -/
theorem rootBound_of_norm_ratios (s : Finset K)
    (hs : ∀ x ∈ s, Function.Injective (fun n : ℕ ↦ x ^ n)) :
    ∃ M : ℕ, 4 ≤ M ∧ ∀ f : K[X], Irreducible f →
      (∃ x ∈ s, ∃ m : ℕ, 0 < m ∧ (f.coeff 0 / f.leadingCoeff) ^ m = x ^ m) →
      RootBound f M := by
  classical
  choose M hM using fun x : ↥s ↦ rootBound_of_norm_ratio (hs x x.property)
  refine ⟨max 4 (Finset.univ.sup M), le_max_left _ _, ?_⟩
  rintro f hf ⟨x, hx, he⟩ p hp z hz
  exact (hM ⟨x, hx⟩ f hf he p hp z hz).trans
    ((Finset.le_sup (f := M) (Finset.mem_univ _)).trans (le_max_right _ _))

/-- The finite-set formulation permits torsion elements in the candidate
set provided the ratio that witnesses the hypothesis is nontorsion. -/
theorem rootBound_of_finite_norm_ratios {s : Set K} (hs : s.Finite) :
    ∃ M : ℕ, 4 ≤ M ∧ ∀ f : K[X], Irreducible f →
      (∃ x ∈ s, Function.Injective (fun n : ℕ ↦ x ^ n) ∧
        ∃ m : ℕ, 0 < m ∧ (f.coeff 0 / f.leadingCoeff) ^ m = x ^ m) →
      RootBound f M := by
  classical
  let t := hs.toFinset.filter (fun x ↦ Function.Injective (fun n : ℕ ↦ x ^ n))
  obtain ⟨M, hM, hb⟩ := rootBound_of_norm_ratios t fun _ h ↦ (Finset.mem_filter.mp h).2
  refine ⟨M, hM, ?_⟩
  rintro f hf ⟨x, hx, hi, he⟩
  exact hb f hf ⟨x, Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hx, hi⟩, he⟩

end Schinzel
