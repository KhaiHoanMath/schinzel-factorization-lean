module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# A monomial reduction obstruction to reciprocal factors

If an integral polynomial reduces to a single nonzero monomial modulo p,
each factor must do so as well. A positive-degree factor must therefore
lose at least one endpoint in reduction. If its two endpoint coefficients
agree up to sign, it loses both. This forces a second power of p in one
of the endpoints of any product with a positive-degree cofactor.
-/

namespace Schinzel
open Polynomial

variable {a b : ℤ[X]} {p : ℕ}

/-- A nonconstant factor that reduces to a monomial must lose an endpoint. -/
private theorem dvd_endpoint_of_monomial (ha : 0 < a.natDegree)
    (hm : (a.map (Int.castRingHom (ZMod p))).natDegree =
      (a.map (Int.castRingHom (ZMod p))).natTrailingDegree) :
    (p : ℤ) ∣ a.leadingCoeff ∨ (p : ℤ) ∣ a.coeff 0 := by
  by_contra! h
  have hl : (a.map (Int.castRingHom (ZMod p))).coeff a.natDegree ≠ 0 := by
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr h.1
  have hc : (a.map (Int.castRingHom (ZMod p))).coeff 0 ≠ 0 := by
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr h.2
  have hd := le_natDegree_of_ne_zero hl
  rw [hm, natTrailingDegree_eq_zero.mpr (.inr hc)] at hd
  exact ha.not_ge hd

/-- A product reducing to a nonzero monomial has two monomial factors
modulo p. This follows from additivity of the two extreme exponents. -/
theorem monomial_reduction_factors (hp : p.Prime)
    (hm : ∃ i, ¬ (p : ℤ) ∣ (a * b).coeff i ∧
      ∀ j, j ≠ i → (p : ℤ) ∣ (a * b).coeff j) :
    (a.map (Int.castRingHom (ZMod p))).natDegree =
      (a.map (Int.castRingHom (ZMod p))).natTrailingDegree ∧
    (b.map (Int.castRingHom (ZMod p))).natDegree =
      (b.map (Int.castRingHom (ZMod p))).natTrailingDegree := by
  let _ : Fact p.Prime := ⟨hp⟩
  let ρ := Int.castRingHom (ZMod p)
  let F := (a*b).map ρ
  obtain ⟨i, hi, hj⟩ := hm
  have he (j : ℕ) : F.coeff j = 0 ↔ (p : ℤ) ∣ (a * b).coeff j := by
    rw [show F = (a*b).map ρ from rfl, coeff_map]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have hn : F ≠ 0 := by
    intro h
    exact hi ((he i).mp (by rw [h, coeff_zero]))
  have huniq (j : ℕ) (hj' : F.coeff j ≠ 0) : j = i :=
    by_contra fun hne => hj' ((he j).mpr (hj _ hne))
  have hd : F.natDegree = F.natTrailingDegree :=
    (huniq _ (leadingCoeff_ne_zero.mpr hn)).trans
      (huniq _ (coeff_natTrailingDegree_ne_zero.mpr hn)).symm
  unfold F at hn hd
  rw [Polynomial.map_mul] at hn hd
  have hA := left_ne_zero_of_mul hn
  have hB := right_ne_zero_of_mul hn
  rw [natDegree_mul hA hB, natTrailingDegree_mul hA hB] at hd
  have ha := (a.map ρ).natTrailingDegree_le_natDegree
  have hb := (b.map ρ).natTrailingDegree_le_natDegree
  unfold ρ at *
  omega

/-- A factor with equal or opposite endpoint coefficients cannot occur
if neither endpoint of the product is divisible by p². -/
theorem no_reciprocal_product (hp : p.Prime) (ha : 0 < a.natDegree) (hb : 0 < b.natDegree)
    (he : a.coeff 0 = a.leadingCoeff ∨ a.coeff 0 = -a.leadingCoeff)
    (hm : ∃ i, ¬ (p : ℤ) ∣ (a * b).coeff i ∧
      ∀ j, j ≠ i → (p : ℤ) ∣ (a * b).coeff j)
    (hl : ¬ (p : ℤ)^2 ∣ (a * b).leadingCoeff)
    (hc : ¬ (p : ℤ)^2 ∣ (a * b).coeff 0) : False := by
  obtain ⟨hm₁, hm₂⟩ := monomial_reduction_factors hp hm
  have heq : (p : ℤ) ∣ a.coeff 0 ↔ (p : ℤ) ∣ a.leadingCoeff := by
    rcases he with h|h
    · rw [h]
    · rw [h, dvd_neg]
  have h₁ := dvd_endpoint_of_monomial ha hm₁
  rw [heq, or_self] at h₁
  rcases dvd_endpoint_of_monomial hb hm₂ with h₂|h₂
  · rw [sq, leadingCoeff_mul] at hl
    exact hl (mul_dvd_mul h₁ h₂)
  · change ¬ (p : ℤ)^2 ∣ constantCoeff (a * b) at hc
    rw [sq, map_mul] at hc
    exact hc (mul_dvd_mul (heq.mpr h₁) h₂)

end Schinzel
