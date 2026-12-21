module

public import Schinzel.MahlerPower
public import Mathlib.FieldTheory.KummerPolynomial

@[expose] public section

/-!
# Descent when taking a prime power lowers the degree

Write M(z) for the Mahler measure of the monic minimal polynomial over ℚ.
For a prime p the binomial over ℚ(z^p) is either irreducible, in which case
M(z^p) = M(z), or has a root y in that field. In the latter case y and
z differ by a root of unity. All their corresponding absolute values agree,
so M(y) ≤ M(z) as soon as the degree of y is at most that of z.
-/

namespace Schinzel

open Polynomial Module IntermediateField

variable {E : Type*} [Field E] [NumberField E]

/-- In the product over all embeddings of the ambient field, each conjugate
is counted with multiplicity equal to the relative degree. -/
theorem mahler_all_embeddings (z : E) :
    ((minpoly ℚ z).map (algebraMap ℚ ℂ)).mahlerMeasure ^ finrank ℚ⟮z⟯ E =
      ∏ σ : E →ₐ[ℚ] ℂ, max 1 ‖σ z‖ := by
  classical
  let b := adjoin.powerBasis (IsIntegral.of_finite ℚ z)
  let : Fintype (ℚ⟮z⟯ →ₐ[ℚ] ℂ) := PowerBasis.AlgHom.fintype b
  have he : minpoly ℚ b.gen = minpoly ℚ z := by
    rw [← minpoly.algebraMap_eq (algebraMap ℚ⟮z⟯ E).injective]
    rfl
  rw [← he, mahler_minpoly_embeddings b]
  symm
  rw [Fintype.prod_equiv algHomEquivSigma (fun σ : E →ₐ[ℚ] ℂ => _) fun σ => max 1 ‖σ.1 b.gen‖,
    ← Finset.univ_sigma_univ, Finset.prod_sigma, ← Finset.prod_pow]
  · refine Finset.prod_congr rfl fun σ _ => ?_
    let : Algebra ℚ⟮z⟯ ℂ := σ.toRingHom.toAlgebra
    simp_rw [Finset.prod_const]
    congr
    exact AlgHom.card ℚ⟮z⟯ E ℂ
  · intro σ
    rfl

/-- The power law with the multiplicities of the two minimal polynomials
retained. -/
theorem mahler_all_embeddings_pow (z : E) (p : ℕ) :
    ((minpoly ℚ (z ^ p)).map (algebraMap ℚ ℂ)).mahlerMeasure ^ finrank ℚ⟮z ^ p⟯ E =
      ((minpoly ℚ z).map (algebraMap ℚ ℂ)).mahlerMeasure ^ (finrank ℚ⟮z⟯ E * p) := by
  rw [pow_mul, mahler_all_embeddings, mahler_all_embeddings, ← Finset.prod_pow]
  simp_rw [map_pow, norm_pow, max_pow_of_nonneg zero_le_one (norm_nonneg _), one_pow]

/-- The degree of z multiplied by the multiplicity of each conjugate. -/
theorem minpoly_degree_mul_multiplicity (z : E) :
    (minpoly ℚ z).natDegree * finrank ℚ⟮z⟯ E = finrank ℚ E := by
  rw [← adjoin.finrank (IsIntegral.of_finite ℚ z), finrank_mul_finrank]

/-- If the binomial is irreducible over the power field, the degree ratio
is exactly p. -/
theorem minpoly_degree_eq_mul_of_irreducible_power (z : E) {p : ℕ} (hp : 0 < p)
    (h : Irreducible (X ^ p - C (AdjoinSimple.gen ℚ (z ^ p)))) :
    (minpoly ℚ z).natDegree = (minpoly ℚ (z ^ p)).natDegree * p := by
  let B := ℚ⟮z ^ p⟯
  have hle : B ≤ ℚ⟮z⟯ := adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self ℚ z) p)
  have hsup : (B⟮z⟯).restrictScalars ℚ = ℚ⟮z⟯ := by
    rw [restrictScalars_adjoin, adjoin_union, adjoin_self, sup_eq_right.mpr hle]
  have hdeg : finrank B ↥B⟮z⟯ = p := by
    have hx : aeval z (X ^ p - C (AdjoinSimple.gen ℚ (z ^ p))) = 0 := by
      rw [aeval_sub, map_pow, aeval_X, aeval_C, AdjoinSimple.algebraMap_gen, sub_self]
    rw [adjoin.finrank (IsIntegral.of_finite B z),
      ← minpoly.eq_of_irreducible_of_monic h hx (monic_X_pow_sub_C _ hp.ne'),
      natDegree_X_pow_sub_C]
  rw [← adjoin.finrank (IsIntegral.of_finite ℚ z), ← adjoin.finrank (IsIntegral.of_finite ℚ (z ^ p)),
    ← hsup]
  change finrank ℚ ↥B⟮z⟯ = finrank ℚ B * p
  rw [← finrank_mul_finrank ℚ B ↥B⟮z⟯, hdeg]

/-- Comparison of the absolute measures of two elements with a common
positive power, allowing unequal exponents. -/
theorem mahler_le_of_pow_eq {x y : E} {m n : ℕ} (hm : 0 < m) (h : y ^ m = x ^ n)
    (hd : (minpoly ℚ y).natDegree * n ≤ (minpoly ℚ x).natDegree * m) :
    ((minpoly ℚ y).map (algebraMap ℚ ℂ)).mahlerMeasure ≤
      ((minpoly ℚ x).map (algebraMap ℚ ℂ)).mahlerMeasure := by
  have hr : finrank ℚ⟮x⟯ E * n ≤ finrank ℚ⟮y⟯ E * m := by
    apply Nat.le_of_mul_le_mul_left _ (finrank_pos (R := ℚ) (M := E))
    calc
      _ = (finrank ℚ⟮x⟯ E * finrank ℚ⟮y⟯ E) * ((minpoly ℚ y).natDegree * n) := by
        rw [← minpoly_degree_mul_multiplicity y]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hd
      _ = _ := by
        rw [← minpoly_degree_mul_multiplicity x]
        ac_rfl
  have h₁ : 1 ≤ ((minpoly ℚ x).map (algebraMap ℚ ℂ)).mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
      rw [((minpoly.monic (IsIntegral.of_finite ℚ x)).map _).leadingCoeff, norm_one])
  apply le_of_pow_le_pow_left₀ (Nat.mul_pos (finrank_pos (R := ℚ⟮y⟯) (M := E)) hm).ne'
    (zero_le_one.trans h₁)
  rw [← mahler_all_embeddings_pow, h, mahler_all_embeddings_pow]
  exact pow_le_pow_right₀ h₁ hr

/-- When a prime power has smaller degree, descend to an algebraic integer
of smaller degree without increasing its absolute Mahler measure. -/
theorem weak_measure_descent {z : E} (hi : IsIntegral ℤ z)
    (hz : Function.Injective (fun i : ℕ => z ^ i)) {p : ℕ} (hp : p.Prime)
    (hd : (minpoly ℚ (z ^ p)).natDegree < (minpoly ℚ z).natDegree) :
    ∃ y : E, IsIntegral ℤ y ∧ Function.Injective (fun i : ℕ => y ^ i) ∧
      (minpoly ℚ y).natDegree < (minpoly ℚ z).natDegree ∧
      ((minpoly ℚ y).map (algebraMap ℚ ℂ)).mahlerMeasure ≤
        ((minpoly ℚ z).map (algebraMap ℚ ℂ)).mahlerMeasure := by
  have hzp : Function.Injective (fun i : ℕ => (z ^ p) ^ i) := by
    intro i j hij
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    apply hz
    simpa only [pow_mul] using hij
  let a := AdjoinSimple.gen ℚ (z ^ p)
  by_cases h : ∃ b : ℚ⟮z ^ p⟯, b ^ p = a
  · obtain ⟨b, hb⟩ := h
    let y : E := b
    have hy : y ^ p = z ^ p := by
      change (algebraMap ℚ⟮z ^ p⟯ E b) ^ p = _
      rw [← map_pow, hb]
      rfl
    have hle : ℚ⟮y⟯ ≤ ℚ⟮z ^ p⟯ := adjoin_simple_le_iff.mpr b.property
    have hdeg : (minpoly ℚ y).natDegree < (minpoly ℚ z).natDegree := by
      apply lt_of_le_of_lt _ hd
      rw [← adjoin.finrank (IsIntegral.of_finite ℚ y),
        ← adjoin.finrank (IsIntegral.of_finite ℚ (z ^ p))]
      exact finrank_le_of_le_right hle
    refine ⟨y, IsIntegral.of_pow hp.pos (hy.symm ▸ hi.pow p), ?_, hdeg,
      mahler_le_of_pow_eq hp.pos hy (Nat.mul_le_mul_right p hdeg.le)⟩
    intro i j hij
    apply hzp
    change y ^ i = y ^ j at hij
    change (z ^ p) ^ i = (z ^ p) ^ j
    rw [← hy, ← pow_mul, ← pow_mul, Nat.mul_comm p i, Nat.mul_comm p j, pow_mul, pow_mul, hij]
  · have hbin : Irreducible (X ^ p - C a) :=
      irreducible_X_pow_sub_C_of_prime hp (fun b hb => h ⟨b,hb⟩)
    refine ⟨z ^ p, hi.pow p, hzp, hd, mahler_le_of_pow_eq Nat.one_pos (pow_one (z ^ p)) ?_⟩
    rw [mul_one, minpoly_degree_eq_mul_of_irreducible_power z hp.pos hbin]

end Schinzel
