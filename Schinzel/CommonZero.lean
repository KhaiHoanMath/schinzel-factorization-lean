module

public import Schinzel.Torsion
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-!
# Common zeros on the one-dimensional torus

A nonunit Laurent polynomial over a field has a zero in the multiplicative
group of its algebraic closure. A torsion zero of an irreducible factor forces
that factor to divide a binomial, by Bézout's identity.
-/

noncomputable section

namespace Schinzel
open LaurentPolynomial

variable {K : Type*} [Field K] {P Q D : LaurentPolynomial K}

/-- Clear the negative exponents and remove the largest power of `X`. The
resulting ordinary polynomial has nonzero constant coefficient, so its roots
lie in the torus. -/
theorem exists_laurent_zero (h : ¬ IsUnit P) :
    ∃ x : (AlgebraicClosure K)ˣ, eval₂ (algebraMap K (AlgebraicClosure K)) x P = 0 := by
  induction P using LaurentPolynomial.induction_on_mul_T with
  | mul_T f n =>
    by_cases hf : f = 0
    · exact ⟨1, by simp [hf]⟩
    obtain ⟨g, hg⟩ : Polynomial.X ^ f.natTrailingDegree ∣ f :=
      Polynomial.X_pow_dvd_iff.mpr fun _ hd ↦
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
    have hc : g.coeff 0 ≠ 0 := by
      rw [← Polynomial.coeff_X_pow_mul g f.natTrailingDegree 0, zero_add, ← hg]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf
    have he : f.toLaurent = T (f.natTrailingDegree : ℤ) * g.toLaurent := by
      conv => lhs; rw [hg, map_mul, Polynomial.toLaurent_X_pow]
    have hdeg : g.degree ≠ 0 := by
      intro hg0
      apply h
      rw [he]
      exact ((isUnit_T _).mul ((Polynomial.isUnit_iff_degree_eq_zero.mpr hg0).map
        Polynomial.toLaurent)).mul (isUnit_T _)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eval₂_eq_zero
      (algebraMap K (AlgebraicClosure K)) g hdeg
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Polynomial.eval₂_at_zero, map_eq_zero_iff _ (algebraMap K _).injective] at hz
      exact hc hz
    refine ⟨Units.mk0 z hz0, ?_⟩
    rw [he, map_mul, map_mul, eval₂_toLaurent, Units.val_mk0, hz, mul_zero, zero_mul]

/-- Vanishing passes from a Laurent polynomial to any of its multiples. -/
lemma eval₂_zero_of_dvd {L : Type*} [Field L] {f : K →+* L} {x : Lˣ}
    (hd : D ∣ P) (hx : eval₂ f x D = 0) : eval₂ f x P = 0 := by
  obtain ⟨Q, rfl⟩ := hd
  rw [map_mul, hx, zero_mul]

/-- Bézout's identity on the torus is equivalent to absence of common zeros.
Both polynomials are allowed to vanish identically. -/
theorem laurent_isCoprime_iff :
    IsCoprime P Q ↔ ∀ x : (AlgebraicClosure K)ˣ,
      eval₂ (algebraMap K (AlgebraicClosure K)) x P = 0 →
      eval₂ (algebraMap K (AlgebraicClosure K)) x Q ≠ 0 := by
  let _ := laurent_pid K
  constructor
  · intro h x hp hq
    have hc := h.map (eval₂ (algebraMap K (AlgebraicClosure K)) x)
    rw [hp, hq, isCoprime_zero_left] at hc
    exact hc.ne_zero rfl
  · intro h
    apply isCoprime_of_irreducible_dvd
    · rintro ⟨rfl, rfl⟩
      exact h 1 (map_zero _) (map_zero _)
    intro D hd hP hQ
    obtain ⟨x, hx⟩ := exists_laurent_zero hd.not_isUnit
    exact h x (eval₂_zero_of_dvd hP hx) (eval₂_zero_of_dvd hQ hx)

lemma eval₂_binom_eq_zero_iff {L : Type*} [Field L] (f : K →+* L) (x : Lˣ) (j : ℕ) :
    eval₂ f x (binom j) = 0 ↔ x ^ (j + 1) = 1 := by
  rw [binom, map_sub, map_one, eval₂_T_n, sub_eq_zero, ← Units.val_pow_eq_pow_val]
  exact ⟨fun h ↦ Units.ext h, fun h ↦ congrArg Units.val h⟩

/-- If all common zeros are torsion, every common irreducible divisor
divides a single binomial `T^(j+1) - 1`. -/
theorem torsion_of_common_zeros
    (h : ∀ x : (AlgebraicClosure K)ˣ,
      eval₂ (algebraMap K (AlgebraicClosure K)) x P = 0 →
      eval₂ (algebraMap K (AlgebraicClosure K)) x Q = 0 →
      ∃ k : ℕ, 0 < k ∧ x ^ k = 1)
    {D : LaurentPolynomial K} (hd : Irreducible D) (hP : D ∣ P) (hQ : D ∣ Q) :
    ∃ j, D ∣ binom j := by
  let _ := laurent_pid K
  obtain ⟨x, hx⟩ := exists_laurent_zero hd.not_isUnit
  obtain ⟨k, hk, hpow⟩ := h x (eval₂_zero_of_dvd hP hx) (eval₂_zero_of_dvd hQ hx)
  cases k with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | succ j =>
    refine ⟨j, (hd.isCoprime_or_dvd _).resolve_left ?_⟩
    intro hc
    exact laurent_isCoprime_iff.mp hc x hx ((eval₂_binom_eq_zero_iff _ x j).mpr hpow)

end Schinzel
