module

public import Schinzel.CommonZero

@[expose] public section

/-!
# Torsion factors and geometric zeros

These equivalences identify the divisibility predicates in `Schinzel.Torsion`
with assertions about the zeros in the algebraic closure. The definition of
`IsCore` additionally records the full multiplicity of every retained factor.
-/

noncomputable section

namespace Schinzel
open LaurentPolynomial
variable {K : Type*} [Field K] {P Q C E : LaurentPolynomial K}

/-- A Laurent polynomial is prime to all the binomials precisely when none
of its geometric zeros on the torus is a root of unity. -/
theorem torsionFreePart_iff :
    TorsionFreePart P ↔ ∀ x : (AlgebraicClosure K)ˣ,
      eval₂ (algebraMap K (AlgebraicClosure K)) x P = 0 →
      ¬ ∃ k : ℕ, 0 < k ∧ x ^ k = 1 := by
  constructor
  · rintro h x hx ⟨k, hk, hkx⟩
    cases k with
    | zero => exact Nat.lt_irrefl _ hk
    | succ j =>
      exact laurent_isCoprime_iff.mp (h j) x hx ((eval₂_binom_eq_zero_iff _ x j).mpr hkx)
  · intro h j
    apply laurent_isCoprime_iff.mpr
    intro x hx he
    exact h x hx ⟨j + 1, Nat.succ_pos _, (eval₂_binom_eq_zero_iff _ x j).mp he⟩

/-- Each zero of a divisor of a product of binomials is a root of unity.
The forward implication works over every extension field. -/
theorem TorsionOnly.root {L : Type*} [Field L] {f : K →+* L} {x : Lˣ}
    (h : TorsionOnly P) (hx : eval₂ f x P = 0) :
    ∃ k : ℕ, 0 < k ∧ x ^ k = 1 := by
  obtain ⟨l, hl⟩ := h
  have hz := eval₂_zero_of_dvd hl hx
  clear hl
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, map_one] at hz
    exact (one_ne_zero hz).elim
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, mul_eq_zero] at hz
    exact hz.elim (fun hj ↦ ⟨j + 1, Nat.succ_pos _, (eval₂_binom_eq_zero_iff f x j).mp hj⟩) ih

/-- Even with arbitrary multiplicities, a nonzero Laurent polynomial has
only torsion zeros if and only if it divides a finite product of binomials. -/
theorem torsionOnly_iff (hp : P ≠ 0) :
    TorsionOnly P ↔ ∀ x : (AlgebraicClosure K)ˣ,
      eval₂ (algebraMap K (AlgebraicClosure K)) x P = 0 →
      ∃ k : ℕ, 0 < k ∧ x ^ k = 1 := by
  let _ := laurent_pid K
  refine ⟨fun h _ hx ↦ h.root hx, ?_⟩
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit u hu => exact fun _ ↦ ⟨[], hu.dvd⟩
  | mul a i ha hi ih =>
    intro h
    obtain ⟨j, hj⟩ := torsion_of_common_zeros (P := i * a) (Q := i * a)
      (fun x hx _ ↦ h x hx) hi (dvd_mul_right _ _) (dvd_mul_right _ _)
    have ht : TorsionOnly i := ⟨[j], by simpa using hj⟩
    exact ht.mul (ih ha fun x hx ↦ h x (eval₂_zero_of_dvd (dvd_mul_left _ _) hx))

/-- Every power of a torsion-free divisor is retained with its original
multiplicity. In particular this applies to each irreducible factor having
a nontorsion zero. -/
theorem IsCore.pow_dvd_iff (h : IsCore P C) (hf : TorsionFreePart Q) (n : ℕ) :
    Q ^ n ∣ C ↔ Q ^ n ∣ P :=
  ⟨fun hd ↦ hd.trans h.dvd, h.greatest (fun j ↦ (hf j).pow_left)⟩

/-- Removing the torsion factors deletes exactly the torsion zeros. -/
theorem IsCore.eval₂_eq_zero_iff (h : IsCore P C) (x : (AlgebraicClosure K)ˣ) :
    eval₂ (algebraMap K (AlgebraicClosure K)) x C = 0 ↔
      eval₂ (algebraMap K (AlgebraicClosure K)) x P = 0 ∧
      ¬ ∃ k : ℕ, 0 < k ∧ x ^ k = 1 := by
  refine ⟨fun hx ↦ ⟨eval₂_zero_of_dvd h.dvd hx, torsionFreePart_iff.mp h.free x hx⟩, ?_⟩
  rintro ⟨hx, hn⟩
  obtain ⟨D, ha, hd⟩ := h.split
  have he := eval₂_zero_of_dvd ha.dvd hx
  rw [map_mul, mul_eq_zero] at he
  exact he.resolve_right fun hz ↦ hn (hd.root hz)

/-- The two cores are coprime if and only if all the common geometric zeros
of the original Laurent polynomials on the torus are torsion. -/
theorem IsCore.isCoprime_iff (h : IsCore P C) (h' : IsCore Q E) :
    IsCoprime C E ↔ ∀ x : (AlgebraicClosure K)ˣ,
      eval₂ (algebraMap K (AlgebraicClosure K)) x P = 0 →
      eval₂ (algebraMap K (AlgebraicClosure K)) x Q = 0 →
      ∃ k : ℕ, 0 < k ∧ x ^ k = 1 := by
  rw [laurent_isCoprime_iff]
  constructor
  · intro hc x hx hy
    by_contra hn
    exact hc x ((h.eval₂_eq_zero_iff x).mpr ⟨hx, hn⟩)
      ((h'.eval₂_eq_zero_iff x).mpr ⟨hy, hn⟩)
  · intro hall x hx hy
    obtain ⟨hz, hn⟩ := (h.eval₂_eq_zero_iff x).mp hx
    exact hn (hall x hz (eval₂_zero_of_dvd h'.dvd hy))

end Schinzel
