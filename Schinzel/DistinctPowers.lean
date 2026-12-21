module

public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

/-!
# Distinct conjugacy classes of powers

If two powers of a nontorsion element were conjugate, an automorphism
of the algebraic closure carrying one to the other would, after a finite
number of iterations, fix the original element. Iteration then gives an
equality of ordinary integer powers of the exponents. Consequently the
minimal polynomials of distinct powers are coprime.
-/

namespace Schinzel
open Polynomial

variable {E : Type*} [Field E] [NumberField E] {z : E}

/-- An automorphism of the algebraic closure has a positive iterate
fixing the image of any given number field. -/
private theorem exists_fixing_power {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (ι : E →ₐ[ℚ] L) (σ : L ≃ₐ[ℚ] L) : ∃ k : ℕ, k ≠ 0 ∧ (σ ^ k) (ι z) = ι z := by
  let g (j : ℕ) := (σ ^ j).toAlgHom.comp ι
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite g
  have h : ∃ i j, i < j ∧ g i = g j := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  obtain ⟨a, b, hab, hg⟩ := h
  refine ⟨b - a, (Nat.sub_pos_of_lt hab).ne', (σ ^ a).injective ?_⟩
  change (σ ^ a * σ ^ (b - a)) (ι z) = _
  rw [← pow_add, Nat.add_sub_of_le hab.le]
  exact DFunLike.congr_fun hg.symm z

/-- Distinct powers of a nontorsion element have distinct minimal
polynomials over the rationals. -/
theorem minpoly_pow_injective (hz : Function.Injective (fun j : ℕ => z ^ j)) :
    Function.Injective (fun j : ℕ => minpoly ℚ (z ^ j)) := by
  let L := AlgebraicClosure ℚ
  let ι : E →ₐ[ℚ] L := IsAlgClosed.lift
  intro p q he
  have hc : IsConjRoot ℚ (ι (z ^ q)) (ι (z ^ p)) :=
    (isConjRoot_algHom_iff ι).mpr (isConjRoot_def.mpr he.symm)
  obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
  obtain ⟨k, hk, hfix⟩ := exists_fixing_power (z := z) ι σ
  rw [map_pow ι, map_pow ι] at hσ
  have hi (j : ℕ) : (σ ^ j) ((ι z) ^ (p ^ j)) = (ι z) ^ (q ^ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ σ, AlgEquiv.mul_apply, pow_succ' p, pow_mul, map_pow σ, hσ,
        ← pow_mul, mul_comm q, pow_mul, map_pow (σ ^ j), ih, pow_succ q, pow_mul]
  have h := hi k
  rw [map_pow (σ ^ k), hfix, ← map_pow ι, ← map_pow ι] at h
  exact Nat.pow_left_injective hk (hz (ι.injective h))

/-- A polynomial vanishing on a finite collection of powers contains
their distinct minimal polynomials as pairwise coprime divisors. -/
theorem sum_minpoly_degrees_le (hz : Function.Injective (fun j : ℕ => z ^ j))
    {s : Finset ℕ} {Q : ℤ[X]} (hne : Q ≠ 0)
    (hv : ∀ p ∈ s, aeval (z ^ p) Q = 0) :
    ∑ p ∈ s, (minpoly ℚ (z ^ p)).natDegree ≤ Q.natDegree := by
  let f (j : ℕ) := minpoly ℚ (z ^ j)
  have hm (j : ℕ) : (f j).Monic := minpoly.monic (IsIntegral.of_finite ℚ _)
  have hi (j : ℕ) : Irreducible (f j) := minpoly.irreducible (IsIntegral.of_finite ℚ _)
  have hd : (∏ j ∈ s, f j) ∣ Q.map (algebraMap ℤ ℚ) := by
    refine Finset.prod_dvd_of_coprime (fun p _ q _ hpq => ?_) (fun p hp => ?_)
    · apply ((hi p).isCoprime_or_dvd (f q)).resolve_right
      intro h
      have ha := dvd_dvd_iff_associated.mp ⟨h, (hi p).dvd_symm (hi q) h⟩
      exact hpq (minpoly_pow_injective hz (eq_of_monic_of_associated (hm p) (hm q) ha))
    · exact minpoly.dvd ℚ (z ^ p) (by rw [aeval_map_algebraMap, hv p hp])
  have hι := FaithfulSMul.algebraMap_injective ℤ ℚ
  have hle := natDegree_le_of_dvd hd ((Polynomial.map_ne_zero_iff hι).mpr hne)
  rw [natDegree_map_eq_of_injective hι, natDegree_prod_of_monic s f (fun p _ => hm p)] at hle
  exact hle

/-- If each power has degree d, there are d times as many distinct
roots as there are exponents. -/
theorem degree_mul_card_le (hz : Function.Injective (fun j : ℕ => z ^ j))
    {s : Finset ℕ} (_hs : ∀ p ∈ s, 0 < p) {d : ℕ}
    (hd : ∀ p ∈ s, (minpoly ℚ (z ^ p)).natDegree = d)
    {Q : ℤ[X]} (hne : Q ≠ 0) (hv : ∀ p ∈ s, aeval (z ^ p) Q = 0) :
    d * s.card ≤ Q.natDegree := by
  have h := sum_minpoly_degrees_le hz hne hv
  rw [Finset.sum_congr rfl hd, Finset.sum_const, smul_eq_mul, mul_comm] at h
  exact h

end Schinzel
