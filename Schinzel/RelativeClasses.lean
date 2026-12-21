module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

/-!
# Ideal class representatives avoiding prescribed primes

A change of scalar lets us arrange that the new integral content
is coprime to any prescribed nonzero integer. For polynomial content
it is convenient to clear denominators in the scalar relation.
-/

namespace Schinzel
open NumberField
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem class_scaled_ideal (I J : (Ideal (𝓞 K))⁰)
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧
      Ideal.span {a} * (I : Ideal (𝓞 K)) = Ideal.span {b} * (J : Ideal (𝓞 K)) := by
  obtain ⟨a, b, ha, hb, he⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  exact ⟨a, b, ha, hb, he⟩

theorem coprime_class_ideal (I : (Ideal (𝓞 K))⁰) (n : ℕ) (hn : n ≠ 0) :
    ∃ J : (Ideal (𝓞 K))⁰, IsCoprime (J : Ideal (𝓞 K)) (Ideal.span {(n : 𝓞 K)}) ∧
      ClassGroup.mk0 I = ClassGroup.mk0 J := by
  have h : Ideal.span {(n : 𝓞 K)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hn)
  obtain ⟨J, he, hc⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk0 I) h
  exact ⟨J, hc, he.symm⟩

theorem coprime_scalar_ideal (I : Ideal (𝓞 K)) (hi : I ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ∃ (J : Ideal (𝓞 K)) (c : K), J ≠ 0 ∧ c ≠ 0 ∧ IsCoprime J (Ideal.span {(n : 𝓞 K)}) ∧
      FractionalIdeal.spanSingleton (𝓞 K)⁰ c * (I : FractionalIdeal (𝓞 K)⁰ K) =
        (J : FractionalIdeal (𝓞 K)⁰ K) := by
  let I' : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hi⟩
  obtain ⟨J, hJ, he⟩ := coprime_class_ideal I' n hn
  obtain ⟨c, hc, heq⟩ := (ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring K).mp he
  exact ⟨J, c, nonZeroDivisors.coe_ne_zero J, hc, hJ, heq⟩

end Schinzel
