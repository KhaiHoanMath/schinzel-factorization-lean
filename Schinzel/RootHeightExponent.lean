module

public import Schinzel.Dobrowolski
public import Schinzel.HeightExponent
public import Schinzel.BoxLower
public import Schinzel.RankOne

@[expose] public section

/-!
# Converting a height estimate into a bound for the exponent

Write d for the degree of an irreducible polynomial p over the base field.
If d ≤ x^x, an upper bound B for the absolute multiplicative height of a
power of a nontorsion root bounds the exponent by O(d x³). The constants
are independent of the polynomial and the exponent.
-/

namespace Schinzel
open Module
open scoped Polynomial
universe u

variable {K : Type u} [Field K] [NumberField K]

theorem adjoinRoot_degree {p : K[X]} [hf : Fact (Irreducible p)] :
    finrank ℚ (AdjoinRoot p) = finrank ℚ K * p.natDegree := by
  let _ : Module.Finite K (AdjoinRoot p) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hf.out.ne_zero).basis
  rw [← finrank_mul_finrank ℚ K (AdjoinRoot p), (AdjoinRoot.powerBasis hf.out.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim]

theorem root_log_height_exponent (K : Type u) [Field K] [NumberField K]
    (B : ℝ) (hb : 1 ≤ B) :
    ∃ C : ℕ, 0 < C ∧ ∀ (p : K[X]) [Fact (Irreducible p)] [NumberField (AdjoinRoot p)]
      (hp : p.coeff 0 ≠ 0), RankOne.NonTorsion p → ∀ (g x : ℕ), 0 < x →
      p.natDegree ≤ x ^ x →
      Height.mulHeight₁ (↑(rootUnit p hp) : AdjoinRoot p) ^ g ≤ B ^ finrank ℚ (AdjoinRoot p) →
      g ≤ C * p.natDegree * x ^ 3 := by
  obtain ⟨A, hA, upper⟩ := height_exponent B hb
  let L := 2 ^ 20 + finrank ℚ K
  have hK : 0 < finrank ℚ K := finrank_pos
  have hL : 2 ≤ L := by unfold L; omega
  refine ⟨A * finrank ℚ K * 2^30 * L ^ 3, by positivity, ?_⟩
  intro p hi _ hp ht g x hx hd hg
  have hx' : x + 1 ≤ L * x := by
    have h := Nat.mul_le_mul_right x hL
    omega
  have hl : L ≤ L * x := Nat.le_mul_of_pos_right L hx
  have hdeg : finrank ℚ (AdjoinRoot p) ≤ (L * x) ^ (L * x) := by
    rw [adjoinRoot_degree]
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < L*x) hx')
    rw [pow_succ']
    exact Nat.mul_le_mul ((Nat.le_add_left _ _).trans hl)
      (hd.trans (Nat.pow_le_pow_left (by omega) _))
  let y : AdjoinRoot p := rootUnit p hp
  have hlo := dobrowolski_height ((Nat.le_add_right _ _).trans hl) y
    (RankOne.root_powers_injective hi.out hp ht) hdeg
  have h := upper _ g _ _ (Height.one_le_mulHeight₁ y) hlo hg
  rw [adjoinRoot_degree] at h
  exact h.trans_eq (by ring)

/-- Polynomial degree ranges are included by increasing x. -/
theorem scaled_power_le (k x : ℕ) (hx : 0 < x) :
    x ^ k ≤ ((k + 1) * x) ^ ((k + 1) * x) := by
  have h := Nat.le_mul_of_pos_right (k+1) hx
  exact (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left x (Nat.succ_pos k)) k).trans
    (Nat.pow_le_pow_right (by omega : 0 < (k + 1)*x) (by omega : k ≤ (k + 1)*x))

theorem root_height_exponent (K : Type u) [Field K] [NumberField K] (k : ℕ)
    (B : ℝ) (hb : 1 ≤ B) :
    ∃ C : ℕ, 0 < C ∧ ∀ (p : K[X]) [Fact (Irreducible p)] [NumberField (AdjoinRoot p)]
      (hp : p.coeff 0 ≠ 0), RankOne.NonTorsion p → ∀ (g x : ℕ), 0 < x →
      p.natDegree ≤ x ^ k →
      Height.mulHeight₁ (↑(rootUnit p hp) : AdjoinRoot p) ^ g ≤ B ^ finrank ℚ (AdjoinRoot p) →
      g ≤ C * p.natDegree * x ^ 5 := by
  obtain ⟨A, ha, hA⟩ := root_log_height_exponent K B hb
  refine ⟨A * (k+1)^3, by positivity, ?_⟩
  intro p _ _ hp ht g x hx hd hg
  apply (hA p hp ht _ _ (by positivity) (hd.trans (scaled_power_le k x hx)) hg).trans
  calc
    _ = A * (k+1)^3 * p.natDegree * x^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide : 3 ≤ 5))

end Schinzel
