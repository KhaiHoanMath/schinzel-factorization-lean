module

public import Schinzel.RamHeightHensel
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-!
# Hensel bounds for a monic polynomial in the sheet variable

Change the order of the two variables to apply the coefficient
recurrence. Integrality of the polynomial at order zero implies
integrality of its monic factors over an integrally closed subring.
-/

noncomputable section
namespace Schinzel.Toric.Hensel
open Polynomial

variable {K : Type*} [Field K] {f g : (PowerSeries K)[X]}

def arrange : (PowerSeries K)[X] →+* PowerSeries K[X] :=
  eval₂RingHom (PowerSeries.map Polynomial.C) (PowerSeries.C Polynomial.X)

theorem coeff_layer (f : (PowerSeries K)[X]) (r i : ℕ) :
    (layer (arrange f) r).coeff i = PowerSeries.coeff r (f.coeff i) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    unfold layer at *
    rw [_root_.map_add,_root_.map_add,coeff_add,hp,hq,coeff_add,_root_.map_add]
  | monomial n a =>
    rw [arrange,coe_eval₂RingHom,eval₂_monomial,← _root_.map_pow,layer,
      PowerSeries.coeff_mul_C,PowerSeries.coeff_map,coeff_C_mul_X_pow,coeff_monomial]
    split <;> rename_i hi <;> simp [hi]

theorem layer_zero (f : (PowerSeries K)[X]) :
    layer (arrange f) 0 = f.map PowerSeries.constantCoeff := by
  ext i
  rw [coeff_layer,PowerSeries.coeff_zero_eq_constantCoeff,coeff_map]

theorem lower_degree (hm : f.Monic) (hd : 0 < f.natDegree) (n : ℕ) :
    (layer (arrange f) (n+1)).natDegree < (layer (arrange f) 0).natDegree := by
  rw [layer_zero,hm.natDegree_map]
  suffices (layer (arrange f) (n+1)).natDegree ≤ f.natDegree-1 from by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_layer]
  rcases eq_or_lt_of_le (show f.natDegree ≤ i by omega) with he|he
  · rw [← he,hm.coeff_natDegree,PowerSeries.coeff_one,ite_eq_right (Nat.succ_ne_zero _)]
  · rw [coeff_eq_zero_of_natDegree_lt he,map_zero]

variable {R : Subring K} [IsIntegrallyClosed R] [IsFractionRing R K]

theorem monic_integral {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (h : p * q ∈ over R) : p ∈ over R := by
  obtain ⟨f,hf⟩ := h
  have he : f.map (algebraMap R K) = p*q := hf
  have hm : f.Monic := by
    have hh : (f.map R.subtype).Monic := he.symm ▸ hp.mul hq
    rw [Monic,leadingCoeff_map_of_injective R.subtype_injective] at hh
    exact R.subtype_injective (hh.trans (map_one R.subtype).symm)
  refine mem_over.mpr fun i => ?_
  have hi := isIntegral_coeff_of_dvd f p hm hp (he.symm ▸ dvd_mul_right p q) i
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact hx ▸ x.property

theorem monic_poles (hf : f.Monic) (hg : g.Monic)
    (df : 0 < f.natDegree) (dg : 0 < g.natDegree)
    (hp : ∀ r i, PowerSeries.coeff r ((f*g).coeff i) ∈ R)
    (r i : ℕ) :
    (f.map PowerSeries.constantCoeff).resultant (g.map PowerSeries.constantCoeff) ^ (2*r-1) *
      PowerSeries.coeff r (f.coeff i) ∈ R := by
  have h (j : ℕ) : layer (arrange f * arrange g) j ∈ over R := by
    rw [← _root_.map_mul]
    exact mem_over.mpr fun l => by rw [coeff_layer]; exact hp j l
  have h₀ : f.map PowerSeries.constantCoeff * g.map PowerSeries.constantCoeff ∈ over R := by
    simpa only [← _root_.map_mul arrange,layer_zero,Polynomial.map_mul] using h 0
  have h₁ : layer (arrange f) 0 ∈ over R := by
    rw [layer_zero]; exact monic_integral (hf.map _) (hg.map _) h₀
  have h₂ : layer (arrange g) 0 ∈ over R := by
    rw [layer_zero]; exact monic_integral (hg.map _) (hf.map _) (by rw [mul_comm]; exact h₀)
  have he := mem_over.mp (pole_growth h h₁ h₂ (by rw [layer_zero]; exact hf.map _)
    (by rw [layer_zero]; exact hg.map _) (lower_degree hf df) (lower_degree hg dg) r).1 i
  unfold divisor at he
  rw [coeff_C_mul,coeff_layer,layer_zero,layer_zero] at he
  exact he

end Schinzel.Toric.Hensel
