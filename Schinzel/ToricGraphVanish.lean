module

public import Schinzel.ToricGraphEliminate
public import Schinzel.ToricExpansion
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

/-!
# Transporting the remainder conditions to a chosen local sheet

The same denominator clears every power of the generator modulo the
prescribed transverse order. Multiply the i-th congruence by the
i-th coefficient of the auxiliary polynomial. Summing in the opposite
order makes each remainder coefficient vanish to that order.
-/

namespace Schinzel.Toric
open Polynomial Finset

variable {K S : Type*} [Field K] [CommRing S] {d R : ℕ}

theorem graph_vanish_mul (φ : Polynomial (K[X]) →+* S) (τ : S) {g : K[X]}
    {u : Fin d → Fin (d-1) → Polynomial (K[X])}
    (h : ∀ i, (φ X)^R ∣ φ (C g)*τ^i.val - ∑ j, φ (u i j)*τ^j.val)
    {G : Fin d → Polynomial (K[X])} (hG : ∀ j, X^R ∣ ∑ i, G i * u i j) :
    (φ X)^R ∣ φ (C g) * (graphWord G).eval₂ φ τ := by
  rw [graphWord,eval₂_finsetSum]
  simp only [eval₂_monomial]
  let v := ∑ i, φ (G i) * ∑ j, φ (u i j)*τ^j.val
  have hv : (φ X)^R ∣ v := by
    unfold v
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    apply Finset.dvd_sum
    intro j _
    rw [← sum_mul]
    have hd := _root_.map_dvd φ (hG j)
    rw [map_pow,map_sum] at hd
    simp only [map_mul] at hd
    exact dvd_mul_of_dvd_left hd _
  have hd : (φ X)^R ∣ φ (C g) * (∑ i, φ (G i) * τ^i.val) - v := by
    unfold v
    rw [mul_sum,← sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [mul_left_comm,← mul_sub]
    exact dvd_mul_of_dvd_right (h i) _
  simpa only [sub_add_cancel] using dvd_add hd hv

theorem graph_vanish (φ : Polynomial (K[X]) →+* S) (τ : S) {g : K[X]}
    (hg : IsUnit (φ (C g))) {u : Fin d → Fin (d-1) → Polynomial (K[X])}
    (h : ∀ i, (φ X)^R ∣ φ (C g)*τ^i.val - ∑ j, φ (u i j)*τ^j.val)
    {G : Fin d → Polynomial (K[X])} (hG : ∀ j, X^R ∣ ∑ i, G i * u i j) :
    (φ X)^R ∣ (graphWord G).eval₂ φ τ :=
  hg.dvd_mul_left.mp (graph_vanish_mul φ τ h hG)

variable {L : Type*} [Field L]

private lemma transverse_dvd_iff (u : PowerSeries (L[X])) :
    PowerSeries.C X ∣ u ↔ PowerSeries.map constantCoeff u = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [map_mul,PowerSeries.map_C]
    simp
  intro h
  have hd (m : ℕ) : X ∣ PowerSeries.coeff m u := by
    apply X_dvd_iff.mpr
    change constantCoeff (PowerSeries.coeff m u) = 0
    rw [← PowerSeries.coeff_map,h,map_zero]
  choose v hv using hd
  refine ⟨PowerSeries.mk v,?_⟩
  ext m : 1
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_mk,hv]

private lemma transverse_prime (L : Type*) [Field L] :
    Prime (PowerSeries.C (X : L[X])) := by
  refine ⟨(map_ne_zero_iff _ PowerSeries.C_injective).mpr X_ne_zero,?_,?_⟩
  · intro h
    have hh := h.map PowerSeries.constantCoeff
    rw [PowerSeries.constantCoeff_C] at hh
    exact not_isUnit_X hh
  · intro u v huv
    rw [transverse_dvd_iff,transverse_dvd_iff]
    rwa [transverse_dvd_iff,map_mul,mul_eq_zero] at huv

theorem graph_cancel (ι : K →+* L) (τ : PowerSeries (L[X])) {g : K[X]}
    (hg : g ≠ 0) (h : (graphExpansion ι X)^R ∣ graphExpansion ι (C g) * τ) :
    (graphExpansion ι X)^R ∣ τ := by
  have hp : Prime (graphExpansion ι X) := by rw [graphExpansion_X]; exact transverse_prime _
  refine hp.pow_dvd_of_dvd_mul_left _ ?_ h
  rw [graphExpansion_X]
  rintro ⟨v,hv⟩
  apply hg
  ext m
  apply ι.injective
  rw [coeff_zero,map_zero,← (show (C g).coeff 0 = g from coeff_C_zero),← graphExpansion_coeff,hv,
    PowerSeries.coeff_C_mul]
  simp

theorem graph_vanish_expansion (ι : K →+* L) (τ : PowerSeries (L[X])) {g : K[X]}
    (hg : g ≠ 0) {u : Fin d → Fin (d-1) → Polynomial (K[X])}
    (h : ∀ i, (graphExpansion ι X)^R ∣ graphExpansion ι (C g)*τ^i.val -
      ∑ j, graphExpansion ι (u i j)*τ^j.val)
    {G : Fin d → Polynomial (K[X])} (hG : ∀ j, X^R ∣ ∑ i, G i * u i j) :
    (graphExpansion ι X)^R ∣ (graphWord G).eval₂ (graphExpansion ι) τ := by
  exact graph_cancel ι _ hg (graph_vanish_mul _ τ h hG)

end Schinzel.Toric
