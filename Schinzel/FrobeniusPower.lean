module

public import Schinzel.GaussPower
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# A Frobenius congruence for powers in a simple extension

If a rational polynomial Q vanishes at z^p, the Frobenius congruence for
the characteristic polynomials of z and z^p forces a p-divisibility at z.
The exponent is the multiplicity of z^p in its characteristic polynomial
over ℚ, at most [K : ℚ] when z^p generates the extension over K.
-/

noncomputable section
namespace Schinzel

open Polynomial IntermediateField Module

section Absolute
variable {E L : Type*} [Field E] [NumberField E] [Field L] [CharZero L] [IsAlgClosed L]

/-- Multiplication by x has each absolute conjugate of x as eigenvalue
with multiplicity [E : ℚ(x)]. -/
private theorem conjugates_charpoly (x : E) :
    (minpoly ℚ x).map (algebraMap ℚ L) ^ finrank ℚ⟮x⟯ E =
      ∏ σ : E →ₐ[ℚ] L, (X - C (σ x)) := by
  let b := adjoin.powerBasis (IsIntegral.of_finite ℚ x)
  have h : (minpoly ℚ x).map (algebraMap ℚ L) =
      ∏ σ : ℚ⟮x⟯ →ₐ[ℚ] L, (X - C (σ b.gen)) := by
    rw [← minpoly_map_eq_prod_embeddings b, show b.gen = AdjoinSimple.gen ℚ x from rfl,
      ← minpoly.algebraMap_eq (algebraMap ℚ⟮x⟯ E).injective, AdjoinSimple.algebraMap_gen]
  rw [h, Fintype.prod_equiv algHomEquivSigma (fun σ : E →ₐ[ℚ] L => X - C (σ x))
    (fun σ => X - C (σ.1 b.gen)), ← Finset.univ_sigma_univ, Finset.prod_sigma,
    ← Finset.prod_pow]
  · refine Finset.prod_congr rfl fun σ _ => ?_
    let _ : Algebra ℚ⟮x⟯ L := σ.toRingHom.toAlgebra
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
  · intro σ
    rfl

private def integralImage {x : E} (hx : IsIntegral ℤ x) (σ : E →ₐ[ℚ] L) :
    integralClosure ℤ L := ⟨σ x, hx.map σ⟩

private theorem conjugates_integral_charpoly {x : E} (hx : IsIntegral ℤ x) :
    (minpoly ℤ x).map (algebraMap ℤ (integralClosure ℤ L)) ^ finrank ℚ⟮x⟯ E =
      ∏ σ : E →ₐ[ℚ] L, (X - C (integralImage hx σ)) := by
  let R := integralClosure ℤ L
  apply Polynomial.map_injective (algebraMap R L) (Subtype.val_injective)
  rw [Polynomial.map_pow, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
    IsScalarTower.algebraMap_eq ℤ ℚ L, ← Polynomial.map_map,
    ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, conjugates_charpoly,
    Polynomial.map_prod]
  exact Finset.prod_congr rfl fun σ _ => by rw [Polynomial.map_sub, map_X, map_C]; rfl

end Absolute

/-- Reduction sends the conjugates of x^p to the Frobenius images of
the conjugates of x. Their product polynomial is unchanged since its
coefficients come from the rational integers. -/
private theorem prime_dvd_conjugate_prod {R ι : Type*} [CommRing R] [Fintype ι]
    {p : ℕ} (hp : p.Prime) (a : ι → R) (j : ι) (P : ℤ[X])
    (he : P.map (algebraMap ℤ R) = ∏ i, (X - C (a i))) :
    (p : R) ∣ (∏ i, (X - C (a i ^ p))).eval (a j) := by
  by_cases hu : IsUnit (p : R)
  · exact hu.dvd
  let _ : Fact p.Prime := ⟨hp⟩
  let I : Ideal R := Ideal.span {(p : R)}
  let S := R ⧸ I
  let ρ : R →+* S := Ideal.Quotient.mk I
  let _ : CharP S p := CharP.quotient R p hu
  have hf : ((∏ i, (X - C (a i))).map ρ).map (frobenius S p) =
      (∏ i, (X - C (a i ^ p))).map ρ := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, frobenius_def, map_pow ρ]
  have hg : (∏ i, (X - C (a i ^ p))).map ρ = (∏ i, (X - C (a i))).map ρ := by
    rw [← hf, ← he, Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
    rw [show ((frobenius S p).comp ρ).comp (algebraMap ℤ R) = ρ.comp (algebraMap ℤ R) from
      Subsingleton.elim _ _]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change ρ _ = 0
  rw [← eval_map_apply, hg, eval_map_apply, eval_prod]
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [eval_sub, eval_X, eval_C, sub_self]), map_zero]

section Evaluation
variable {E : Type*} [Field E] [NumberField E] {z : E} {p : ℕ}

private theorem prime_dvd_integral_eval (hi : IsIntegral ℤ z) (hp : p.Prime)
    (Q : ℤ[X]) (h : aeval (z ^ p) Q = 0)
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] (τ : E →ₐ[ℚ] L) :
    (p : integralClosure ℤ L) ∣ (aeval (integralImage hi τ) Q) ^ finrank ℚ⟮z ^ p⟯ E := by
  let R := integralClosure ℤ L
  let a : (E →ₐ[ℚ] L) → R := integralImage hi
  have hf := prime_dvd_conjugate_prod hp a τ (minpoly ℤ z ^ finrank ℚ⟮z⟯ E)
    (by rw [Polynomial.map_pow]; exact conjugates_integral_charpoly hi)
  have he : (∏ σ, (X - C (a σ ^ p))) =
      (minpoly ℤ (z ^ p)).map (algebraMap ℤ R) ^ finrank ℚ⟮z ^ p⟯ E := by
    rw [conjugates_integral_charpoly (hi.pow p)]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have ht : a σ ^ p = integralImage (hi.pow p) σ := Subtype.ext (map_pow σ z p).symm
    rw [ht]
  rw [he, eval_pow, eval_map, ← aeval_def] at hf
  exact hf.trans (pow_dvd_pow_of_dvd (_root_.map_dvd (aeval (integralImage hi τ))
    (minpoly.isIntegrallyClosed_dvd (hi.pow p) h)) _)

private theorem integral_div_of_embedding (hi : IsIntegral ℤ z) (hp : p.Prime)
    (Q : ℤ[X]) (h : aeval (z ^ p) Q = 0) {d : ℕ} (hd : finrank ℚ⟮z ^ p⟯ E ≤ d)
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] (τ : E →ₐ[ℚ] L) :
    IsIntegral ℤ ((aeval z Q) ^ d / (p : E)) := by
  have ht := prime_dvd_integral_eval hi hp Q h τ
  obtain ⟨u, hu⟩ := ht.trans (pow_dvd_pow _ hd)
  have he := congrArg (integralClosure ℤ L).val hu
  rw [map_pow, ← aeval_algHom_apply, map_mul, map_natCast] at he
  let φ := τ.restrictScalars ℤ
  have he' : (aeval (φ z) Q) ^ d = (p : L) * (u : L) := he
  rw [aeval_algHom_apply] at he'
  apply (isIntegral_algHom_iff φ φ.injective).mp
  rw [map_div₀, map_pow, map_natCast, he', mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  exact u.property

/-- A congruence in the ring of all algebraic integers descends to
the original field by the injectivity of the algebra map. -/
theorem integral_eval_div_prime_of_finrank (hi : IsIntegral ℤ z) (hp : p.Prime)
    (Q : ℤ[X]) (h : aeval (z ^ p) Q = 0) {d : ℕ} (hd : finrank ℚ⟮z ^ p⟯ E ≤ d) :
    IsIntegral ℤ ((aeval z Q) ^ d / (p : E)) :=
  integral_div_of_embedding hi hp Q h hd (IsScalarTower.toAlgHom ℚ E (AlgebraicClosure E))

end Evaluation

variable {K : Type*} [Field K] [NumberField K] {f : K[X]} [hf : Fact (Irreducible f)]

/-- Over the field generated by the tautological root, the remaining
degree is at most the degree of the coefficient field. -/
theorem finrank_adjoin_root_le :
    finrank ℚ⟮AdjoinRoot.root f⟯ (AdjoinRoot f) ≤ finrank ℚ K := by
  let E := AdjoinRoot f
  let x := AdjoinRoot.root f
  let _ : Module.Finite K E := Module.Finite.of_basis (AdjoinRoot.powerBasis hf.out.ne_zero).basis
  let _ : NumberField E := NumberField.of_module_finite K E
  have hle : finrank K E ≤ finrank ℚ ℚ⟮x⟯ := by
    have hq := minpoly.monic (IsIntegral.of_finite ℚ x)
    have hm := natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower ℚ K x)
      (hq.map _).ne_zero
    rw [hq.natDegree_map] at hm
    rw [adjoin.finrank (IsIntegral.of_finite ℚ x)]
    have he : (minpoly K x).natDegree = finrank K E := by
      exact (AdjoinRoot.powerBasis hf.out.ne_zero).natDegree_minpoly.trans
        (AdjoinRoot.powerBasis hf.out.ne_zero).finrank.symm
    rwa [← he]
  change finrank ℚ⟮x⟯ E ≤ finrank ℚ K
  apply Nat.le_of_mul_le_mul_left _ (finrank_pos (R := ℚ) (M := ℚ⟮x⟯))
  rw [finrank_mul_finrank ℚ ℚ⟮x⟯ E, ← finrank_mul_finrank ℚ K E, mul_comm _ (finrank ℚ K)]
  exact Nat.mul_le_mul_left _ hle

/-- A p-th root in the original root field yields a divisibility by p
with exponent independent of the degree of f and of the relation Q. -/
theorem integral_eval_div_prime {z : AdjoinRoot f} (hi : IsIntegral ℤ z)
    {p : ℕ} (hp : p.Prime) (hz : z ^ p = AdjoinRoot.root f)
    (Q : ℤ[X]) (h : aeval (z ^ p) Q = 0) :
    IsIntegral ℤ ((aeval z Q) ^ (finrank ℚ K) / (p : AdjoinRoot f)) := by
  let _ : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hf.out.ne_zero).basis
  let _ : NumberField (AdjoinRoot f) := NumberField.of_module_finite K _
  apply integral_eval_div_prime_of_finrank hi hp Q h
  rw [hz]
  exact finrank_adjoin_root_le

end Schinzel
