module

public import Schinzel.IntermediateCrossings

@[expose] public section

/-!
# Reduction to a local theorem for power series

In the normal crossing criterion only the discriminant in the
complete local ring occurs. The power of the substitution is arbitrary.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial

variable {K L : Type*} [Field K] [Field L] {σ : Type*}

lemma NormalCrossings.mul_unit {f u : MvPowerSeries σ L}
    (h : NormalCrossings f) (hu : IsUnit u) : NormalCrossings (f*u) := by
  obtain ⟨n,v,hv,rfl⟩ := h
  exact ⟨n,v*u,hv.mul hu,mul_assoc ..⟩

theorem local_discr_crossings (ι : K →+* L) [CharZero L]
    {P : Polynomial (Polynomial (K[X]))} (hm : P.Monic) (hd : 2 ≤ P.natDegree)
    (ho : Ordered (branch (P.map cornerBase))) (hn : branch (P.map cornerBase) ≠ 0) :
    NormalCrossings (P.map (localSeries ι)).discr := by
  let _ := charZero_of_injective_algebraMap
    (show Function.Injective (algebraMap L (MvPowerSeries (Option Unit) L)) from
      MvPowerSeries.C_injective)
  unfold branch at ho hn
  rw [derivative_map,natDegree_map_eq_of_injective cornerBase_injective,
    natDegree_map_eq_of_injective cornerBase_injective,resultant_map_map] at ho hn
  let p := P.map (localSeries ι)
  have hc := localSeries_crossings ι _ hn ho
  have hder : NormalCrossings (resultant p p.derivative p.natDegree p.derivative.natDegree) := by
    unfold p
    rw [derivative_map,natDegree_map_eq_of_injective (localSeries_injective ι),
      natDegree_map_eq_of_injective (localSeries_injective ι),resultant_map_map]
    exact hc
  have hp : 0 < p.degree := by
    rw [← natDegree_pos_iff_degree_pos,show p.natDegree = P.natDegree from hm.natDegree_map _]
    omega
  rw [natDegree_derivative,resultant_deriv hp,(hm.map _).leadingCoeff,mul_one] at hder
  let u : MvPowerSeries (Option Unit) L := (-1)^(p.natDegree*(p.natDegree-1)/2)
  have hu : IsUnit u := isUnit_one.neg.pow _
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  have hh := hder.mul_unit (isUnit_of_dvd_one ⟨u,(mul_comm v u).trans hv |>.symm⟩)
  change NormalCrossings (u*p.discr*v) at hh
  rwa [mul_comm u,mul_assoc,hv,mul_one] at hh

/-- Only the one-root conclusion of the two-variable Abhyankar–Jung
theorem, restricted to degree greater than two and the case of
no simple root in the closed fibre. -/
def HigherLocalAJ (L : Type*) [Field L] : Prop :=
  ∀ p : Polynomial (MvPowerSeries (Option Unit) L), p.Monic → 3 ≤ p.natDegree →
    NormalCrossings p.discr →
    (∀ a, (p.map MvPowerSeries.constantCoeff).IsRoot a →
      (p.map MvPowerSeries.constantCoeff).derivative.eval a = 0) →
    ∃ m : ℕ, ∃ hm : m ≠ 0,
      ∃ f, (p.map (MvPowerSeries.expand m hm).toRingHom).IsRoot f

end Schinzel.Toric
