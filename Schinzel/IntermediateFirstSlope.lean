module

public import Schinzel.IntermediateCrossings
public import Schinzel.ToricAJFull

@[expose] public section

/-!
# The projected Newton polyhedron of a centered equation

Project the exponent (u,j) from the monic term onto the horizontal
plane. Up to a common factor the projected exponent is u/(d-j).
A least projected exponent is a vertex dominating every coordinate
simultaneously from below. All comparisons are made without division.
-/

namespace Schinzel.Toric

variable {σ L : Type*} [Field L]

def LeastSlope (p : Polynomial (MvPowerSeries σ L)) : Prop :=
  ∃ i < p.natDegree, ∃ n, MvPowerSeries.coeff n (p.coeff i) ≠ 0 ∧
    ∀ j < p.natDegree, ∀ e, MvPowerSeries.coeff e (p.coeff j) ≠ 0 →
      (p.natDegree-j) • n ≤ (p.natDegree-i) • e

/-- Only the one-vertex assertion for irreducible centered equations
in two base variables, and only in degree at least three. -/
def FirstSlope (L : Type*) [Field L] : Prop :=
  ∀ p : Polynomial (MvPowerSeries (Option Unit) L), p.Monic → Irreducible p →
    3 ≤ p.natDegree → NormalCrossings p.discr → p.nextCoeff = 0 → LeastSlope p

open MvPowerSeries

private lemma divide_monomial {f : MvPowerSeries σ L} {n : σ →₀ ℕ}
    (h : ∀ e, coeff e f ≠ 0 → n ≤ e) :
    ∃ g : MvPowerSeries σ L, f = g * monomial n 1 ∧ (coeff n f ≠ 0 → IsUnit g) := by
  classical
  let g : MvPowerSeries σ L := fun e => coeff (e+n) f
  have hg (e : σ →₀ ℕ) : coeff e g = coeff (e+n) f := rfl
  refine ⟨g,?_,?_⟩
  · ext e
    rw [coeff_mul_monomial]
    split
    next he => rw [hg,tsub_add_cancel_of_le he,mul_one]
    next he => exact not_ne_iff.mp fun hc => he (h e hc)
  · intro hn
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,← coeff_zero_eq_constantCoeff_apply,hg,
      zero_add]
    exact hn

lemma divide_expanded {f : MvPowerSeries σ L} {n : σ →₀ ℕ} {m k : ℕ}
    (hm : m ≠ 0) (h : ∀ e, coeff e f ≠ 0 → k • n ≤ m • e) :
    ∃ g : MvPowerSeries σ L, expand m hm f = g * (monomial n 1)^k ∧
      (m = k → coeff n f ≠ 0 → IsUnit g) := by
  have hle : ∀ t, coeff t (expand m hm f) ≠ 0 → k • n ≤ t := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := support_expand_subset m hm f (show t ∈ (expand m hm f).support from ht)
    exact h e he
  obtain ⟨g,hg,hgu⟩ := divide_monomial hle
  refine ⟨g,by rw [monomial_pow,one_pow]; exact hg,?_⟩
  intro hmk hn
  apply hgu
  rw [← hmk,coeff_expand_smul]
  exact hn

end Schinzel.Toric
