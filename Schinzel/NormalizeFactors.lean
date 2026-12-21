module

public import Schinzel.MonomialLine
public import Schinzel.Flip
public import Schinzel.Normal

@[expose] public section

/-!
# Primitive integral representatives of rational Laurent factors

Once denominators have been cleared, choose the smallest positive
absolute value attainable at one fixed nonzero coefficient. No common
integral divisor greater than one can remain. The two scalars used
to normalize a factorization disappear after cross multiplication.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra
variable {n : ℕ}

namespace NormalizeFactors

theorem two_terms {A : Laurent ℚ n} (hne : A ≠ 0) (ha : ¬ IsUnit A) :
    2 ≤ A.coeff.support.card := by
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hne)
  by_contra! h
  have hle := Finset.card_le_one.mp (show A.coeff.support.card ≤ 1 by omega)
  have he : A = single v (A.coeff v) := by
    conv => lhs; rw [← AddMonoidAlgebra.sum_coeff_single A, Finsupp.sum]
    apply Finset.sum_eq_single_of_mem v hv
    exact fun w hw hwv => (hwv (hle w hw v hv)).elim
  exact ha (he.symm ▸ monomial_unit v (Finsupp.mem_support_iff.mp hv))

theorem divide {C : Laurent ℤ n} {p : ℕ} (h : ∀ x, (p : ℤ) ∣ C.coeff x) :
    ∃ D : Laurent ℤ n, C = p • D := by
  let D : Laurent ℤ n :=
    coeffEquiv.symm (C.coeff.mapRange (fun x => x / p) (Int.zero_ediv _))
  refine ⟨D, ?_⟩
  ext x
  rw [coeff_smul, Finsupp.smul_apply, nsmul_eq_mul]
  exact (Int.mul_ediv_cancel' (h x)).symm

theorem primitive_scale {A : Laurent ℚ n} (ha : A ≠ 0) :
    ∃ (C : Laurent ℤ n) (q : ℚ), q ≠ 0 ∧ rational C = q • A ∧
      ∀ p : ℕ, 1 < p → ∃ x, ¬ (p : ℤ) ∣ C.coeff x := by
  classical
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr ha)
  let P (r : ℕ) := ∃ (C : Laurent ℤ n) (q : ℚ),
    q ≠ 0 ∧ rational C = q • A ∧ (C.coeff v).natAbs = r
  have hex : ∃ r, P r := by
    obtain ⟨d, hd, C, he⟩ := Flip.exists_denominator A
    exact ⟨_, C, d, Nat.cast_ne_zero.mpr hd.ne', by rw [Nat.cast_smul_eq_nsmul]; exact he, rfl⟩
  obtain ⟨C, q, hq, he, hc⟩ := Nat.find_spec hex
  have hn : C.coeff v ≠ 0 := by
    have hs := congrArg (fun B : Laurent ℚ n => B.coeff.support) he
    rw [support_rational, coeff_smul, Finsupp.support_smul_eq hq] at hs
    exact Finsupp.mem_support_iff.mp (hs.symm ▸ hv)
  refine ⟨C, q, hq, he, fun p hp => ?_⟩
  by_contra! hd
  obtain ⟨D, hD⟩ := divide hd
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he' : rational D = (q / p) • A := by
    apply smul_right_injective _ hp'
    dsimp only
    rw [smul_smul, mul_div_cancel₀ _ hp', ← he, hD, Nat.cast_smul_eq_nsmul]
    simp only [rational, map_nsmul]
  have hle := Nat.find_min' hex (show P (D.coeff v).natAbs from
    ⟨D, _, div_ne_zero hq hp', he', rfl⟩)
  rw [← hc, hD, coeff_smul, Finsupp.smul_apply, nsmul_eq_mul, Int.natAbs_mul,
    Int.natAbs_natCast] at hle
  rw [hD, coeff_smul, Finsupp.smul_apply, nsmul_eq_mul] at hn
  exact (lt_mul_of_one_lt_left (Int.natAbs_pos.mpr (right_ne_zero_of_mul hn)) hp).not_ge hle

theorem card {A : Laurent ℚ n} (hne : A ≠ 0) (ha : ¬ IsUnit A)
    {C : Laurent ℤ n} {q : ℚ} (hq : q ≠ 0) (he : rational C = q • A) :
    2 ≤ C.coeff.support.card := by
  rw [← support_rational, he, coeff_smul, Finsupp.support_smul_eq hq]
  exact two_terms hne ha

theorem proportional {F G : Laurent ℤ n} {q : ℚ} (he : rational G = q • rational F)
    (x y : Vec n) : G.coeff x * F.coeff y = G.coeff y * F.coeff x := by
  have hc (i : Vec n) : (G.coeff i : ℚ) = q * (F.coeff i : ℚ) := by
    have h := congrArg (fun A : Laurent ℚ n => A.coeff i) he
    rw [rational, rational, coeff_mapRingHom, coeff_smul, Finsupp.smul_apply,
      smul_eq_mul, coeff_mapRingHom] at h
    exact h
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, Int.cast_mul, hc, hc, mul_right_comm]

end NormalizeFactors

theorem normalize_factors {n p : ℕ} {F : Laurent ℤ n} (hp : p.Prime) {A B : Laurent ℚ n}
    (he : rational F = A * B) (ha : ¬ IsUnit A) (hb : ¬ IsUnit B) (hf : rational F ≠ 0) :
    ∃ C D : Laurent ℤ n, 2 ≤ C.coeff.support.card ∧ 2 ≤ D.coeff.support.card ∧
      (∃ x, ¬ (p : ℤ) ∣ C.coeff x) ∧ (∃ x, ¬ (p : ℤ) ∣ D.coeff x) ∧
      ∀ x y, (C * D).coeff x * F.coeff y = (C * D).coeff y * F.coeff x := by
  rw [he] at hf
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.mp hf
  obtain ⟨C, q, hq, hC, hc⟩ := NormalizeFactors.primitive_scale hA
  obtain ⟨D, r, hr, hD, hd⟩ := NormalizeFactors.primitive_scale hB
  refine ⟨C, D, NormalizeFactors.card hA ha hq hC, NormalizeFactors.card hB hb hr hD,
    hc p hp.one_lt, hd p hp.one_lt, NormalizeFactors.proportional (q := q * r) ?_⟩
  have hm : rational (C * D) = rational C * rational D :=
    map_mul (mapRingHom (Vec n) (algebraMap ℤ ℚ)) C D
  rw [hm, hC, hD, smul_mul_assoc, mul_smul_comm, smul_smul, he]

end Schinzel
