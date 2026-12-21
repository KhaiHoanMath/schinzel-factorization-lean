module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

/-!
# The first degree of a plane factor

Exchanging the two variables identifies the maximum degree of the
coefficient polynomials with the ordinary degree in the outer variable.
This gives the required bound for every divisor of the ambient equation.
-/

namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {F G : Polynomial (K[X])} {L : ℕ}

/-- The change of variables (x,y) ↦ (y,x). -/
noncomputable def exchangePlane : Polynomial (K[X]) →+* Polynomial (K[X]) :=
  eval₂RingHom (eval₂RingHom (C.comp C) X) (C X)

theorem exchangePlane_coeff (P : Polynomial (K[X])) (i j : ℕ) :
    ((exchangePlane P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add _ _ hu hv => simp only [map_add, coeff_add, hu, hv]
  | monomial m A =>
    have hc : exchangePlane (C A) = A.map C := by
      rw [exchangePlane, coe_eval₂RingHom, eval₂_C]
      rfl
    have hx : exchangePlane X = (C X : Polynomial (K[X])) := by
      rw [exchangePlane, coe_eval₂RingHom, eval₂_X]
    rw [← C_mul_X_pow_eq_monomial, map_mul, hc, map_pow, hx, ← map_pow, coeff_mul_C,
      coeff_map, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split <;> simp

theorem exchangePlane_ne_zero (hg : G ≠ 0) : exchangePlane G ≠ 0 := by
  intro he
  apply hg
  ext j i
  rw [← exchangePlane_coeff, he, coeff_zero, coeff_zero, coeff_zero, coeff_zero]

theorem innerDegree_iff :
    (∀ j, (G.coeff j).natDegree ≤ L) ↔ (exchangePlane G).natDegree ≤ L := by
  constructor
  · intro hG
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    ext j
    rw [exchangePlane_coeff, coeff_eq_zero_of_natDegree_lt ((hG j).trans_lt hk), coeff_zero]
  · intro hG j
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [← exchangePlane_coeff, coeff_eq_zero_of_natDegree_lt (hG.trans_lt hk), coeff_zero]

theorem innerDegree_of_dvd (hg : G ≠ 0) (hd : F ∣ G)
    (hG : ∀ j, (G.coeff j).natDegree ≤ L) :
    ∀ j, (F.coeff j).natDegree ≤ L :=
  innerDegree_iff.mpr ((natDegree_le_of_dvd (_root_.map_dvd exchangePlane hd)
    (exchangePlane_ne_zero hg)).trans (innerDegree_iff.mp hG))

end Schinzel
