module

public import Schinzel.RamHeightPair
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section

/-!
# The central resultant as a polynomial

A lifted splitting gives a factorization of the central equation in
the polynomial ring itself. Its two factors have a nonzero resultant
as soon as the central equation is separable over the function field.
-/

namespace Schinzel.Toric
open Polynomial Hensel

variable {K : Type*} [Field K] {P : Polynomial (Polynomial (K[X]))}
    {F G : GraphFactor K} {β : K[X]}

theorem LiftedPair.central (h : LiftedPair P F G) :
    (P.map (evalRingHom (0:K[X]))).map (algebraMap _ (FractionRing K[X])) =
      layer F 0 * layer G 0 := by
  rw [← graphSeries_zero]
  have he : graphSeries P = F*G := by
    ext r i
    exact (graphSeries_coeff P r i).trans (h.eq r i).symm
  rw [he,layer,layer,layer,PowerSeries.coeff_zero_eq_constantCoeff,map_mul]

theorem LiftedPair.exists_divisor (h : LiftedPair P F G)
    (hsep : ((P.map (evalRingHom (0:K[X]))).map
      (algebraMap _ (FractionRing K[X]))).Separable) :
    ∃ β : K[X], β ≠ 0 ∧ divisor F G = algebraMap _ _ β := by
  have hn := (Nat.zero_le _).trans_lt (h.lower₁ 0)
  have hr := mem_over.mp (divisor_mem h.first h.second hn) 0
  rw [coeff_C_zero] at hr
  obtain ⟨β,hβ⟩ := hr
  rw [h.central] at hsep
  have hd : divisor F G ≠ 0 :=
    ((isUnit_resultant_iff_isCoprime h.monic₁).mpr hsep.isCoprime).ne_zero
  exact ⟨β,fun he => hd (hβ.symm.trans (by rw [he,map_zero])),hβ.symm⟩

private theorem resultant_dvd_derivative {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {p q : R[X]} (hp : 0 < p.natDegree) (hq : 0 < q.natDegree) :
    p.resultant q ∣ (p*q).resultant (p*q).derivative := by
  have hn : (p*q).natDegree = p.natDegree + q.natDegree :=
    natDegree_mul (ne_zero_of_natDegree_gt hp) (ne_zero_of_natDegree_gt hq)
  rw [hn,resultant_mul_left _ _ _ _ le_rfl]
  apply dvd_mul_of_dvd_left
  rw [natDegree_derivative,hn,derivative_mul,
    resultant_add_mul_right _ _ _ _ _ (by rw [natDegree_derivative]; omega) le_rfl,
    show p.natDegree + q.natDegree - 1 = p.derivative.natDegree + q.natDegree by
      rw [natDegree_derivative]; omega,resultant_mul_right _ _ _ _ le_rfl]
  exact dvd_mul_left _ _

theorem LiftedPair.divisor_dvd [CharZero K] (h : LiftedPair P F G)
    (he : divisor F G = algebraMap _ _ β) :
    β ∣ (P.map (evalRingHom (0:K[X]))).resultant
      (P.map (evalRingHom (0:K[X]))).derivative := by
  let φ := algebraMap K[X] (FractionRing K[X])
  have hinj := IsFractionRing.injective K[X] (FractionRing K[X])
  obtain ⟨p,hp⟩ := (mem_lifts (f := φ) _).mp
    ((lifts_iff_coeff_lifts _).mpr (mem_over.mp h.first))
  obtain ⟨q,hq⟩ := (mem_lifts (f := φ) _).mp
    ((lifts_iff_coeff_lifts _).mpr (mem_over.mp h.second))
  have hA : P.map (evalRingHom (0:K[X])) = p*q := by
    apply Polynomial.map_injective φ hinj
    rw [Polynomial.map_mul,hp,hq]
    exact h.central
  have hB : β = p.resultant q := by
    apply hinj
    rw [← he,divisor,← hp,← hq,natDegree_map_eq_of_injective hinj,
      natDegree_map_eq_of_injective hinj,resultant_map_map]
  rw [hA,hB]
  apply resultant_dvd_derivative
  · rw [← natDegree_map_eq_of_injective hinj p,hp]
    exact (Nat.zero_le _).trans_lt (h.lower₁ 0)
  · rw [← natDegree_map_eq_of_injective hinj q,hq]
    exact (Nat.zero_le _).trans_lt (h.lower₂ 0)

end Schinzel.Toric
