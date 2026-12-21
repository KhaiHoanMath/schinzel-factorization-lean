module

public import Schinzel.ToricModelBranch

@[expose] public section

/-!
# Simple intersection after clearing a torus equation

Along the graph, the Euler derivative of a Laurent equation becomes
the ordinary derivative multiplied by the nonzero coordinate y. The
nonvanishing is unchanged when a monomial denominator is cleared.
-/

namespace Schinzel.Toric
open Polynomial AddMonoidAlgebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {B : ℕ} {x : Lˣ} {A : Laurent K 2}

private theorem euler_monomial (n : ℕ) (r : K) :
    X * (monomial n r).derivative = monomial n ((n:K)*r) := by
  ext k
  cases k with
  | zero =>
    simp [coeff_monomial,Finsupp.single_apply]
    rintro rfl
    simp
  | succ k =>
    rw [coeff_X_mul,coeff_derivative,coeff_monomial,coeff_monomial]
    simp only [Finsupp.single_apply]
    split
    · subst n
      push_cast
      ring
    · simp

private theorem euler_plain (p : K[X]) :
    euler RankOne.coordinate.toAddMonoidHom (RankOne.collapse.symm p.toLaurent) =
      RankOne.collapse.symm (X*p.derivative).toLaurent := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,euler_add,hp,hq,derivative_add,mul_add,map_add,map_add]
  | monomial n r =>
    rw [euler_monomial,← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,
      toLaurent_C_mul_X_pow,toLaurent_C_mul_X_pow,← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T,RankOne.collapse,symm_mapDomainRingEquiv,
      mapDomainRingEquiv_single,mapDomainRingEquiv_single,euler_single]
    simp

theorem graph_coeff_zero (B : ℕ) (p : Polynomial (K[X])) :
    ((graphSubstitution B p).coeff 0).toLaurent = spec (slope B) (cornerBase p) := by
  rw [coeff_zero_eq_eval_zero]
  exact central_toLaurent B p

theorem graph_coeff_derivative (B : ℕ) (p : Polynomial (K[X])) :
    (X*((graphSubstitution B p).coeff 0).derivative).toLaurent =
      spec (slope B) (euler (line (slope B)) (cornerBase p)) := by
  apply RankOne.collapse.symm.injective
  rw [← euler_plain,graph_coeff_zero,← euler_spec_collapse]

theorem graph_value (x : Lˣ) (B : ℕ) (p : Polynomial (K[X])) :
    aeval (x:L) ((graphSubstitution B p).coeff 0) =
      LaurentPolynomial.eval₂ (algebraMap K _) x (spec (slope B) (cornerBase p)) := by
  rw [← graph_coeff_zero,LaurentPolynomial.eval₂_toLaurent,aeval_def]

theorem graph_value_unit (x : Lˣ) (B : ℕ) {p : Polynomial (K[X])}
    (hu : IsUnit (cornerBase p)) :
    aeval (x:L) ((graphSubstitution B p).coeff 0) ≠ 0 := by
  rw [graph_value]
  exact ((hu.map (spec (slope B))).map (LaurentPolynomial.eval₂ (algebraMap K _) x)).ne_zero

theorem graph_simple {p s : Polynomial (K[X])} (hu : IsUnit (cornerBase s))
    (hp : cornerBase p = A * cornerBase s)
    (hx : LaurentPolynomial.eval₂ (algebraMap K _) x (spec (slope B) A) = 0)
    (he : LaurentPolynomial.eval₂ (algebraMap K _) x
      (spec (slope B) (euler (line (slope B)) A)) ≠ 0) :
    aeval (x:L) ((graphSubstitution B p).coeff 0) = 0 ∧
    aeval (x:L) ((graphSubstitution B p).coeff 0).derivative ≠ 0 := by
  constructor
  · rw [graph_value,hp,map_mul,map_mul,hx,zero_mul]
  · have hs := graph_value_unit x B hu
    rw [graph_value] at hs
    have hd : aeval (x:L) (X*((graphSubstitution B p).coeff 0).derivative) ≠ 0 := by
      rw [aeval_def,← LaurentPolynomial.eval₂_toLaurent,graph_coeff_derivative,hp,euler_mul,
        map_add,map_mul,map_mul,map_add,map_mul,map_mul,hx,zero_mul,add_zero]
      exact mul_ne_zero he hs
    rw [map_mul] at hd
    exact right_ne_zero_of_mul hd

end Schinzel.Toric
