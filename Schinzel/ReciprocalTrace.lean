module

public import Schinzel.ReciprocalSplit
public import Schinzel.Flip
public import Schinzel.TraceSymmetric

@[expose] public section

/-!
# Centering a reciprocal Laurent polynomial

A reciprocal polynomial is fixed by inversion up to multiplication
by a Laurent unit. Evaluation at the two fixed points 1 and -1 of
inversion determines the scalar of this unit and the parity of its
exponent. Removing half the exponent then gives an invariant
representative.
-/

noncomputable section
namespace Schinzel
open LaurentPolynomial

variable {K : Type*} [Field K] {P : LaurentPolynomial K}

/-- At any fixed point of inversion, the associating unit evaluates to
one, since the torsion-free part cannot vanish there. -/
private theorem reciprocal_multiplier (ht : TorsionFreePart P)
    {U : LaurentPolynomial K} (he : P * U = RankOne.power (-1) P)
    (x : Kˣ) (hx : x * x = 1) : eval₂ (RingHom.id K) x U = 1 := by
  have hbin : eval₂ (RingHom.id K) x (binom 1) = 0 :=
    (eval₂_binom_eq_zero_iff _ _ _).mpr (by rw [show 1 + 1 = 2 by rfl, sq, hx])
  have hc := (ht 1).map (eval₂ (RingHom.id K) x)
  rw [hbin, isCoprime_zero_right] at hc
  apply mul_left_cancel₀ hc.ne_zero
  have hi : x ^ (-1 : ℤ) = x := by rw [zpow_neg_one, inv_eq_of_mul_eq_one_right hx]
  rw [mul_one, ← map_mul, he, eval₂_power, hi]

variable [CharZero K]

/-- The reciprocal unit is a monomial with coefficient one and even exponent. -/
theorem reciprocal_even_shift (ht : TorsionFreePart P) (hr : Reciprocal P) :
    ∃ m : ℤ, invert P = P * T (m + m) := by
  obtain ⟨u,hu⟩ := hr
  obtain ⟨v,c,_,he⟩ := unit_single (u.isUnit.map (RankOne.collapse (K := K)).symm)
  apply_fun RankOne.collapse at he
  rw [RingEquiv.apply_symm_apply, RankOne.collapse,
    AddMonoidAlgebra.mapDomainRingEquiv_single, single_eq_C_mul_T] at he
  obtain ⟨k,hk⟩ : ∃ k : ℤ, u.val = C c * T k := ⟨_,he⟩
  have hc := reciprocal_multiplier ht hu 1 (one_mul _)
  rw [hk, eval₂_C_mul_T, one_zpow, Units.val_one, mul_one, RingHom.id_apply] at hc
  rw [hc,map_one,one_mul] at hk
  have hz := reciprocal_multiplier ht hu (-1) (by simp)
  rw [hk, eval₂_T, neg_one_zpow_eq_ite] at hz
  have hev : Even k := by
    by_contra hn
    rw [ite_eq_right hn] at hz
    have hb : (-1 : K) = 1 := hz
    exact (by norm_num : (-1 : K) ≠ 1) hb
  obtain ⟨m,hm⟩ := hev
  rw [hk,hm,power_neg_one_eq_invert] at hu
  exact ⟨m,hu.symm⟩

/-- A translation of the exponents centers the reciprocal polynomial
at zero. -/
theorem reciprocal_center (ht : TorsionFreePart P) (hr : Reciprocal P) :
    ∃ m : ℤ, invert (P * T m) = P * T m := by
  obtain ⟨m,hm⟩ := reciprocal_even_shift ht hr
  exact ⟨m, by rw [map_mul,hm,invert_T,mul_assoc,← T_add,add_neg_cancel_right]⟩

/-- Every reciprocal torsion-free Laurent polynomial is a polynomial
in the trace coordinate, up to a Laurent unit. -/
theorem exists_trace_associate (ht : TorsionFreePart P) (hr : Reciprocal P) :
    ∃ f : Polynomial K, Associated P (traceMap K f) := by
  obtain ⟨m,hm⟩ := reciprocal_center ht hr
  obtain ⟨f,hf⟩ := exists_traceMap hm
  exact ⟨f, by rw [hf]; exact associated_mul_unit_right _ _ (isUnit_T _)⟩

end Schinzel
