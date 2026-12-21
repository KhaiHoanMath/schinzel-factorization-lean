module

public import Schinzel.ReciprocalSplit
public import Schinzel.RankOneLaurent

@[expose] public section

/-!
# The end coefficients of a reciprocal polynomial

For an ordinary representative with nonzero constant term, Laurent
reciprocity gives association to its reversal already in the polynomial
ring. Comparing the two end coefficients eliminates the scalar unit.
-/

namespace Schinzel
open Polynomial

variable {K : Type*} [Field K] {f : K[X]}

theorem associated_reverse_of_reciprocal (h0 : f.coeff 0 ≠ 0)
    (hr : Reciprocal f.toLaurent) : Associated f f.reverse := by
  have hs := RankOne.power_associated_signed (-1) f
  rw [RankOne.signedExpand, ite_eq_left (by decide : (-1 : ℤ) < 0),
    show (-1 : ℤ).natAbs = 1 by rfl, expand_one] at hs
  have ha := Associated.trans hr hs
  have hrev : f.reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse, leadingCoeff_ne_zero]
    rintro rfl
    simp at h0
  exact dvd_dvd_iff_associated.mp
    ⟨(RankOne.toLaurent_dvd_iff h0).mp ha.dvd, (RankOne.toLaurent_dvd_iff hrev).mp ha.symm.dvd⟩

theorem reciprocal_endpoints_field (h0 : f.coeff 0 ≠ 0) (hr : Reciprocal f.toLaurent) :
    f.coeff 0 = f.leadingCoeff ∨ f.coeff 0 = -f.leadingCoeff := by
  obtain ⟨u, hu⟩ := associated_reverse_of_reciprocal h0 hr
  rw [eq_C_of_degree_eq_zero (degree_coe_units u)] at hu
  have hc := congrArg (fun p : K[X] => p.coeff 0) hu
  have hl := congrArg leadingCoeff hu
  rw [coeff_mul_C, coeff_zero_reverse] at hc
  rw [leadingCoeff_mul, leadingCoeff_C, reverse_leadingCoeff, trailingCoeff,
    natTrailingDegree_eq_zero.mpr (Or.inr h0)] at hl
  apply eq_or_eq_neg_of_sq_eq_sq
  calc
    f.coeff 0 ^ 2 = f.coeff 0 * (f.leadingCoeff * (u : K[X]).coeff 0) := by rw [hl, sq]
    _ = f.leadingCoeff * (f.coeff 0 * (u : K[X]).coeff 0) := mul_left_comm _ _ _
    _ = f.leadingCoeff ^ 2 := by rw [hc, sq]

theorem reciprocal_endpoints {a : ℤ[X]} (h0 : a.coeff 0 ≠ 0)
    (hr : Reciprocal (a.map (algebraMap ℤ ℚ)).toLaurent) :
    a.coeff 0 = a.leadingCoeff ∨ a.coeff 0 = -a.leadingCoeff := by
  have hi := IsFractionRing.injective ℤ ℚ
  have hc : (a.map (algebraMap ℤ ℚ)).coeff 0 ≠ 0 := by
    rw [coeff_map, map_ne_zero_iff _ hi]
    exact h0
  have h := reciprocal_endpoints_field hc hr
  rw [coeff_map, leadingCoeff_map_of_injective hi, ← map_neg] at h
  exact h.imp (fun e => hi e) (fun e => hi e)

end Schinzel
