module

public import Schinzel.DetectPrimes
public import Schinzel.FibreWidth

@[expose] public section

/-!
# Support bounds for the auxiliary equation on a test line

The number of terms in a varying factor can be large. Its exponent
differences, however, are controlled by the ambient restriction. A
monomial shift places the factor itself in the corresponding box.
-/

namespace Schinzel
open Module Matrix AddMonoidAlgebra
open scoped Matrix
variable {K : Type*} [Field K] {n B D : ℕ} {P : Laurent K n}

theorem translate_window (hp : P ≠ 0)
    (hb : ∀ u ∈ P.coeff.support, ∀ v ∈ P.coeff.support, radius (u-v) ≤ B) :
    ∃ R ∈ window K n B, Associated P R := by
  obtain ⟨v,hv⟩ := Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hp)
  refine ⟨P * single (-v) 1, mem_window.mpr ?_, associated_mul_unit_right _ _
    (monomial_unit _ one_ne_zero)⟩
  intro u hu i
  have h : u+v ∈ P.coeff.support := by
    rw [Finsupp.mem_support_iff, coeff_mul_single_apply, neg_neg, mul_one] at hu
    simpa [Finsupp.mem_support_iff,add_comm] using hu
  have hle := hb _ h v hv
  rw [add_sub_cancel_right] at hle
  exact (inBox_radius _ i).trans hle

theorem window_power (hp : P ∈ window K n B) (e : ℕ) : P^e ∈ window K n (e*B) := by
  induction e with
  | zero =>
    rw [pow_zero,zero_mul]
    exact single_mem_window (v := (0:Vec n)) (by intro i; simp) 1
  | succ e ih => rw [pow_succ, Nat.succ_mul]; exact window_mul ih hp

theorem window_product (S : Finset ℕ) (f : ℕ → Laurent K n)
    (h : ∀ p ∈ S, f p ∈ window K n B) : (∏ p ∈ S, f p) ∈ window K n (S.card*B) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty,zero_mul]
    exact single_mem_window (v := (0:Vec n)) (by intro i; simp) 1
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, Nat.succ_mul,Nat.add_comm]
    exact window_mul (h p (Finset.mem_insert_self ..))
      (ih fun q hq => h _ (Finset.mem_insert_of_mem hq))

variable [NumberField K]

theorem testPower_window (hp : P ∈ window K n (D^2)) {p : ℕ} (h : p ≤ D^2) :
    testPower P p ∈ window K n (D^(2 * (finrank ℚ K).factorial + 2)) := by
  apply mem_window.mpr
  intro x hx i
  let a : ℤ := (p^(finrank ℚ K).factorial:ℕ)
  let V : Mat n := a • (1 : Mat n)
  change x ∈ (P.coeff.mapDomain V.vecMulLinear.toAddMonoidHom).support at hx
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
  change v ᵥ* V = x at he
  rw [← he,show V = a • (1 : Mat n) by rfl, vecMul_smul, vecMul_one, Pi.smul_apply,
    smul_eq_mul, Int.natAbs_mul, pow_add, pow_mul]
  exact Nat.mul_le_mul (by simpa [a] using Nat.pow_le_pow_left h (finrank ℚ K).factorial)
    (mem_window.mp hp v hv i)

theorem testPower_product_window (hp : P ∈ window K n (D^2)) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p ≤ D^2) (hk : S.card ≤ D) {e : ℕ} (he : e ≤ D) :
    (∏ p ∈ S, testPower P p)^e ∈ window K n (D^(2*(finrank ℚ K).factorial + 4)) := by
  have h := window_power (window_product S (testPower P) fun p h =>
    testPower_window hp (hs p h)) e
  refine window_mono ?_ h
  refine (Nat.mul_le_mul he (Nat.mul_le_mul hk (le_refl _))).trans_eq ?_
  rw [← Nat.mul_assoc, ← sq, ← pow_add]
  congr 1
  omega

theorem testPower_product_avoids (hi : Irreducible P) (hv : Visible P)
    {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (e : ℕ) :
    ¬ P ∣ (∏ p ∈ S, testPower P p)^e := by
  let _ := laurent_ufd K n
  suffices h : ¬ P ∣ ∏ p ∈ S, testPower P p from fun hd =>
    h (hi.prime.dvd_of_dvd_pow hd)
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact fun h => hi.not_isUnit (isUnit_of_dvd_one h)
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    refine hi.prime.not_dvd_mul (hv.not_dvd_power_pull ?_) ?_
    · exact one_lt_pow₀ (hs p (Finset.mem_insert_self ..)).one_lt
        (Nat.factorial_pos _).ne'
    · exact ih fun q hq => hs _ (Finset.mem_insert_of_mem hq)

end Schinzel
