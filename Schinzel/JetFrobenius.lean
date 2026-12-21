module

public import Schinzel.FrobeniusPower
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-!
# Frobenius divisibility from vanishing derivatives

If the first T Taylor coefficients of an integral polynomial vanish at
an algebraic integer z, then the polynomial is divisible over the integers
by the T-th power of the minimal polynomial. At z^p each copy of this
factor contributes a factor p, by reduction modulo p.
-/

noncomputable section
namespace Schinzel
open Polynomial

/-- Reduction modulo p commutes with the integer polynomial Q, and in
characteristic p its evaluation commutes with the Frobenius map. -/
theorem prime_dvd_aeval_pow {R : Type*} [CommRing R] {x : R} {Q : ℤ[X]}
    (hx : aeval x Q = 0) {p : ℕ} (hp : p.Prime) : (p : R) ∣ aeval (x ^ p) Q := by
  by_cases hu : IsUnit (p : R)
  · exact hu.dvd
  let _ : Fact p.Prime := ⟨hp⟩
  let I : Ideal R := Ideal.span {(p : R)}
  let S := R ⧸ I
  let ρ : R →ₐ[ℤ] S := (Ideal.Quotient.mk I).toIntAlgHom
  let _ : CharP S p := CharP.quotient R p hu
  let σ : S →ₐ[ℤ] S := (frobenius S p).toIntAlgHom
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change ρ (aeval (x ^ p) Q) = 0
  rw [← aeval_algHom_apply, map_pow, show ρ x ^ p = σ (ρ x) from rfl,
    aeval_algHom_apply, aeval_algHom_apply, hx, map_zero, map_zero]

variable {E : Type*} [Field E] [NumberField E] {z : E} {Q : ℤ[X]} {T : ℕ}

/-- The minimal polynomial of an algebraic integer is separable at z.
Indeed, its derivative is nonzero and has strictly smaller degree. -/
private theorem minpoly_derivative_nonzero (hi : IsIntegral ℤ z) :
    aeval z (derivative (minpoly ℤ z)) ≠ 0 := by
  intro h
  have hn := (minpoly.natDegree_pos hi).ne'
  exact (natDegree_derivative_lt hn).not_ge
    (natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hi h) (derivative_ne_zero.mpr hn))

/-- Divisibility of both Q and Q' by a positive power of the minimal
polynomial forces one further copy of this factor in Q. -/
private theorem minpoly_pow_step (hi : IsIntegral ℤ z) {t : ℕ}
    (hq : (minpoly ℤ z) ^ (t + 1) ∣ Q)
    (hd : (minpoly ℤ z) ^ (t + 1) ∣ derivative Q) :
    (minpoly ℤ z) ^ (t + 1 + 1) ∣ Q := by
  let f := minpoly ℤ z
  obtain ⟨R, he⟩ := hq
  rw [he, derivative_mul] at hd
  have h := dvd_sub hd (dvd_mul_right (f ^ (t + 1)) (derivative R))
  rw [add_sub_cancel_right] at h
  change f ^ (t + 1) ∣ derivative (f ^ (t + 1)) * R at h
  rw [derivative_pow_succ, mul_comm (C _) (f ^ t), mul_assoc, mul_assoc,
    ← mul_assoc (C _) (derivative f) R, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero t (minpoly.ne_zero hi))] at h
  have hz := (minpoly.isIntegrallyClosed_dvd_iff hi _).mpr h
  rw [map_mul, map_mul, aeval_C] at hz
  have hn : algebraMap ℤ E (↑t + 1) ≠ 0 := by
    rw [map_add, map_natCast, map_one]
    exact_mod_cast Nat.succ_ne_zero t
  have hr := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn (minpoly_derivative_nonzero hi))
  rw [he, pow_succ _ (t + 1)]
  exact mul_dvd_mul dvd_rfl (minpoly.isIntegrallyClosed_dvd hi hr)

theorem minpoly_pow_dvd_of_jets (hi : IsIntegral ℤ z)
    (hv : ∀ j : ℕ, j < T → aeval z ((derivative^[j]) Q) = 0) :
    (minpoly ℤ z) ^ T ∣ Q := by
  induction T generalizing Q with
  | zero => simp
  | succ t ih =>
    cases t with
    | zero =>
      rw [pow_one]
      exact minpoly.isIntegrallyClosed_dvd hi (hv 0 (by decide))
    | succ t =>
      apply minpoly_pow_step hi (ih fun j hj => hv j (by omega))
      apply ih
      intro j hj
      simpa only [Function.iterate_succ_apply] using hv (j + 1) (by omega)

/-- Vanishing of T consecutive derivatives at an algebraic integer
forces divisibility of the value at its p-th power by p^T in the ring
of integers. This includes the case T = 0. -/
theorem integral_jet_frobenius (hi : IsIntegral ℤ z)
    (hv : ∀ j : ℕ, j < T → aeval z ((derivative^[j]) Q) = 0)
    {p : ℕ} (hp : p.Prime) : IsIntegral ℤ (aeval (z ^ p) Q / (p : E) ^ T) := by
  let R := integralClosure ℤ E
  let a : R := ⟨z, hi⟩
  have ha : aeval a (minpoly ℤ z) = 0 := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    rw [← aeval_algHom_apply, show R.val a = z from rfl, minpoly.aeval, map_zero]
  have hd := _root_.map_dvd (aeval (a ^ p)) (minpoly_pow_dvd_of_jets hi hv)
  rw [map_pow] at hd
  obtain ⟨u, hu⟩ := (pow_dvd_pow_of_dvd (prime_dvd_aeval_pow ha hp) T).trans hd
  have he := congrArg R.val hu
  rw [← aeval_algHom_apply, map_pow, show R.val a = z from rfl, map_mul, map_pow,
    map_natCast] at he
  rw [he, mul_div_cancel_left₀ _ (pow_ne_zero T (Nat.cast_ne_zero.mpr hp.ne_zero))]
  exact u.property

end Schinzel
