module

public import Schinzel.ToricClosedContacts
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

/-!
# Expansion of a bivariate polynomial along the graph

The outer polynomial variable is the transverse parameter. To use
the order in the first variable, interchange the two variables and
embed the coefficients in the field of the chosen sheet.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial

variable {K L : Type*} [Field K] [Field L] (ι : K →+* L)

/-- Expand in the inner variable, leaving a polynomial in the outer variable. -/
def graphExpansion (ι : K →+* L) : Polynomial (K[X]) →+* PowerSeries (L[X]) :=
  coeToPowerSeries.ringHom.comp
    ((mapRingHom (mapRingHom ι)).comp Bivariate.swap.toRingEquiv.toRingHom)

private theorem swap_coeff (p : Polynomial (K[X])) (m j : ℕ) :
    ((Bivariate.swap p).coeff m).coeff j = (p.coeff j).coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
  | monomial n f =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,C_mul_X_pow_eq_monomial,
      coeff_monomial,coeff_monomial]
    simp only [Finsupp.single_apply]
    split <;> simp

theorem graphExpansion_coeff (p : Polynomial (K[X])) (m j : ℕ) :
    (PowerSeries.coeff m (graphExpansion ι p)).coeff j = ι ((p.coeff j).coeff m) := by
  change (PowerSeries.coeff m (↑((Bivariate.swap p).map (mapRingHom ι)) :
    PowerSeries (L[X]))).coeff j = _
  rw [coeff_coe,coeff_map]
  change (((Bivariate.swap p).coeff m).map ι).coeff j = _
  rw [coeff_map,swap_coeff]

theorem graphExpansion_X : graphExpansion ι X = PowerSeries.C X := by
  change (↑((Bivariate.swap X).map (mapRingHom ι)) : PowerSeries (L[X])) = _
  rw [Bivariate.swap_Y,map_C,coe_C]
  exact congrArg PowerSeries.C (map_X ι)

theorem graphExpansion_degree (p : Polynomial (K[X])) (m : ℕ) :
    (PowerSeries.coeff m (graphExpansion ι p)).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [graphExpansion_coeff,coeff_eq_zero_of_natDegree_lt hj,coeff_zero,map_zero]

theorem graphExpansion_bound {p : Polynomial (K[X])} {H : ℕ}
    (hp : p ≠ 0) (hd : ∀ j, (p.coeff j).natDegree < H) :
    ¬ PowerSeries.X^H ∣ graphExpansion ι p := by
  intro h
  apply hp
  ext j m
  rw [coeff_zero,coeff_zero]
  rcases lt_or_ge m H with hm|hm
  · apply ι.injective
    rw [← graphExpansion_coeff,PowerSeries.X_pow_dvd_iff.mp h _ hm,coeff_zero,map_zero]
  exact coeff_eq_zero_of_natDegree_lt ((hd j).trans_le hm)

end Schinzel.Toric
