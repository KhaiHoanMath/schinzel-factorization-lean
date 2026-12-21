module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

/-!
# Higher derivatives of a root and the discriminant

Let D be a derivation on a coefficient ring. One polynomial expression
for the n-th derivative of a root works simultaneously in every target
carrying an extension of D. Bézout's identity for the discriminant clears
the first derivative. Differentiating the cleared identity costs at most
two further powers of the discriminant per step. No division in the target
ring is involved.
-/

namespace Schinzel.Toric
open Polynomial
universe u

variable {R : Type u} [CommRing R]

/-- The chain rule at an arbitrary point, with the first summand accounting
for differentiation of coefficients. Only the existence of this polynomial
is needed. -/
theorem exists_coefficient_derivative (D : R → R) (p : R[X]) :
    ∃ q : R[X], ∀ (S : Type u) [CommRing S] (φ : R →+* S) (δ : S → S),
      (∀ x y, δ (x+y) = δ x + δ y) →
      (∀ x y, δ (x*y) = δ x*y + x*δ y) →
      (∀ x, δ (φ x) = φ (D x)) →
      ∀ y : S, δ ((p.map φ).eval y) =
        (q.map φ).eval y + (p.derivative.map φ).eval y * δ y := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨C (D a),?_⟩
    intro S _ φ δ _ _ h y
    rw [map_C,eval_C,h,map_C,eval_C,derivative_C,Polynomial.map_zero,eval_zero,zero_mul,add_zero]
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b,?_⟩
    intro S _ φ δ h₁ h₂ h y
    rw [Polynomial.map_add,eval_add,h₁,ha S φ δ h₁ h₂ h,hb S φ δ h₁ h₂ h,
      Polynomial.map_add,eval_add,derivative_add,Polynomial.map_add,eval_add]
    ring
  | monomial n a ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q*X,?_⟩
    intro S _ φ δ h₁ h₂ h y
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,Polynomial.map_mul,map_X,
      eval_mul,eval_X,h₂,hq S φ δ h₁ h₂ h]
    simp only [mul_one,Polynomial.map_mul,map_X,eval_mul,eval_X,Polynomial.map_add,eval_add]
    ring

variable [IsDomain R] [CharZero R] {p : R[X]}

/-- Bézout's identity with the sign of the discriminant absorbed into
the two polynomial multipliers. -/
theorem exists_discr_bezout (hp : p.Monic) (hd : 0 < p.natDegree) :
    ∃ a b : R[X], p*a + p.derivative*b = C p.discr := by
  obtain ⟨a,b,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant p p.derivative le_rfl le_rfl
    (Or.inl hd.ne')
  rw [natDegree_derivative,resultant_deriv (natDegree_pos_iff_degree_pos.mp hd),
    hp.leadingCoeff,mul_one] at he
  let s : R := (-1)^(p.natDegree*(p.natDegree-1)/2)
  have hs : IsUnit s := isUnit_one.neg.pow _
  obtain ⟨v,hv⟩ := hs.exists_right_inv
  refine ⟨a*C v,b*C v,?_⟩
  rw [← mul_assoc,← mul_assoc,← add_mul,he,← map_mul]
  change C (s * p.discr * v) = _
  rw [mul_right_comm,hv,one_mul]

theorem exists_first_derivative_polynomial (hp : p.Monic) (hd : 0 < p.natDegree)
    (D : R → R) :
    ∃ q : R[X], ∀ (S : Type u) [CommRing S] (φ : R →+* S) (δ : S → S),
      (∀ x y, δ (x+y) = δ x + δ y) →
      (∀ x y, δ (x*y) = δ x*y + x*δ y) →
      (∀ x, δ (φ x) = φ (D x)) →
      ∀ y : S, (p.map φ).IsRoot y → (q.map φ).eval y = φ p.discr * δ y := by
  obtain ⟨a,b,he⟩ := exists_discr_bezout hp hd
  obtain ⟨c,hc⟩ := exists_coefficient_derivative D p
  refine ⟨-(b*c),?_⟩
  intro S _ φ δ h₁ h₂ h y hy
  have hzero : δ 0 = 0 := by
    have h₀ := h₁ 0 0
    rw [zero_add] at h₀
    exact add_left_cancel (h₀.symm.trans (add_zero _).symm)
  have hv := congrArg (fun f : R[X] => (f.map φ).eval y) he
  have hw := hc S φ δ h₁ h₂ h y
  rw [IsRoot.def] at hy
  simp only [Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,hy,
    zero_mul,zero_add,map_C,eval_C] at hv
  rw [hy,hzero] at hw
  rw [Polynomial.map_neg,Polynomial.map_mul,eval_neg,eval_mul,
    eq_neg_of_add_eq_zero_left hw.symm,← hv]
  ring

private theorem cleared_power {S : Type*} [CommRing S] (δ : S → S)
    (h₂ : ∀ x y, δ (x*y) = δ x*y + x*δ y) (d : S) (m : ℕ) :
    d * δ (d^m) = m * d^m * δ d := by
  induction m with
  | zero =>
    have h₀ := h₂ 1 1
    rw [one_mul,one_mul,mul_one] at h₀
    rw [pow_zero,show δ 1 = 0 from add_left_cancel (h₀.symm.trans (add_zero _).symm)]
    simp
  | succ m ih =>
    rw [pow_succ,h₂,mul_add,← mul_assoc,ih,Nat.cast_succ]
    ring

private theorem next_derivative {S : Type*} [CommRing S] (δ : S → S)
    (h₂ : ∀ x y, δ (x*y) = δ x*y + x*δ y)
    {d r a b y z : S} {m : ℕ}
    (hr : r = d^m*z) (he : δ r = a + b * δ y) :
    d*(d*a+b*(d*δ y)) - m*d*δ d*r = d^(m+2)*δ z := by
  have hzero : d * (a + b * δ y) = m * d^m * δ d * z + d * (d^m * δ z) := by
    rw [← he,hr,h₂,mul_add,← mul_assoc,cleared_power δ h₂]
  rw [show d*a+b*(d*δ y) = d * (a + b * δ y) by ring,hzero,hr,pow_add]
  ring

/-- The first denominator is one discriminant. The index n starts at
zero for the first derivative, giving exponent 2n+1. -/
theorem exists_succ_derivative_polynomial (hp : p.Monic) (hd : 0 < p.natDegree)
    (D : R → R) (n : ℕ) :
    ∃ q : R[X], ∀ (S : Type u) [CommRing S] (φ : R →+* S) (δ : S → S),
      (∀ x y, δ (x+y) = δ x + δ y) →
      (∀ x y, δ (x*y) = δ x*y + x*δ y) →
      (∀ x, δ (φ x) = φ (D x)) →
      ∀ y : S, (p.map φ).IsRoot y →
        (q.map φ).eval y = φ p.discr ^ (2*n+1) * (δ^[n+1]) y := by
  obtain ⟨b,hb⟩ := exists_first_derivative_polynomial hp hd D
  induction n with
  | zero =>
    refine ⟨b,?_⟩
    intro S _ φ δ h₁ h₂ h y hy
    rw [Nat.mul_zero,Nat.zero_add,pow_one,Function.iterate_one]
    exact hb S φ δ h₁ h₂ h y hy
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨a,ha⟩ := exists_coefficient_derivative D q
    let m := 2*n+1
    let d := p.discr
    refine ⟨C d*(C d*a + q.derivative*b) - C ((m:R)*d*D d)*q,?_⟩
    intro S _ φ δ h₁ h₂ h y hy
    rw [show 2*(n+1)+1 = m+2 by unfold m; omega,Function.iterate_succ_apply']
    simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,map_C,
      eval_sub,eval_add,eval_C,eval_mul,map_mul,map_natCast,Polynomial.map_natCast,eval_natCast,← h,hb S φ δ h₁ h₂ h y hy]
    exact next_derivative δ h₂ (hq S φ δ h₁ h₂ h y hy) (ha S φ δ h₁ h₂ h y)

/-- A single polynomial valid for the chosen order, over all extensions of D. -/
theorem exists_derivative_polynomial (hp : p.Monic) (hd : 0 < p.natDegree)
    (D : R → R) (n : ℕ) :
    ∃ q : R[X], ∃ m : ℕ, ∀ (S : Type u) [CommRing S] (φ : R →+* S) (δ : S → S),
      (∀ x y, δ (x+y) = δ x + δ y) →
      (∀ x y, δ (x*y) = δ x*y + x*δ y) →
      (∀ x, δ (φ x) = φ (D x)) →
      ∀ y : S, (p.map φ).IsRoot y →
        (q.map φ).eval y = φ p.discr ^ m * (δ^[n]) y := by
  cases n with
  | zero =>
    refine ⟨X,0,?_⟩
    intro S _ φ δ _ _ _ y _
    rw [map_X,eval_X,pow_zero,one_mul,Function.iterate_zero_apply]
  | succ n =>
    obtain ⟨q,hq⟩ := exists_succ_derivative_polynomial hp hd D n
    exact ⟨q,2*n+1,hq⟩

end Schinzel.Toric
