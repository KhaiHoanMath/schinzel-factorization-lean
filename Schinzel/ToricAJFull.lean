module

public import Schinzel.IntermediateIrreducibleAJ
public import Schinzel.IntermediateIteratedExpansion

@[expose] public section

/-!
# Simultaneous splitting from a single branch

After extracting a root the residual monic polynomial again has a
normal crossing discriminant. The power introduced at the next step
is applied to all previously extracted roots as well, giving a
single simultaneous substitution for the original polynomial.
-/

namespace Schinzel.Toric
open Polynomial

theorem monic_discr_map {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    {p : R[X]} (hp : p.Monic) (e : R →+* S) : (p.map e).discr = e p.discr := by
  rcases p.natDegree.eq_zero_or_pos with h | h
  · rw [eq_C_of_natDegree_eq_zero h, map_C, discr_C, discr_C, map_one]
  have hm : 0 < (p.map e).natDegree := by rwa [hp.natDegree_map e]
  have hr := resultant_deriv (natDegree_pos_iff_degree_pos.mp hm)
  rw [derivative_map, hp.natDegree_map e, resultant_map_map,
    (hp.map e).leadingCoeff, resultant_deriv (natDegree_pos_iff_degree_pos.mp h),
    hp.leadingCoeff, mul_one, mul_one, _root_.map_mul, _root_.map_pow, map_neg, map_one] at hr
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hr.symm

variable {L : Type*} [Field L]

lemma NormalCrossings.expand {σ : Type*} {f : MvPowerSeries σ L}
    (hf : NormalCrossings f) {m : ℕ} (hm : m ≠ 0) :
    NormalCrossings ((MvPowerSeries.expand m hm).toRingHom f) := by
  obtain ⟨n,u,hu,rfl⟩ := hf
  refine ⟨m • n,_,hu.map (MvPowerSeries.expand m hm).toRingHom,?_⟩
  rw [map_mul]
  exact congrArg (· * _) (MvPowerSeries.expand_monomial m hm n (1 : L))

theorem IrreducibleLocalAJ.classicalAJ [IsAlgClosed L] [CharZero L]
    (h : IrreducibleLocalAJ L) : ClassicalAJ L := by
  let _ : IsDomain (MvPowerSeries (Option Unit) L) := NoZeroDivisors.to_isDomain _
  let _ := charZero_of_injective_algebraMap
    (show Function.Injective (algebraMap L (MvPowerSeries (Option Unit) L)) from
      MvPowerSeries.C_injective)
  intro p hp ho
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    rcases p.natDegree.eq_zero_or_pos with hz|hz
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [eq_C_of_natDegree_eq_zero hz, map_C]
      exact Splits.C _
    obtain ⟨m,hm,x,hx⟩ := seriesRoot_of_irreducible h p hp hz ho
    let e := (MvPowerSeries.expand (σ := Option Unit) (R := L) m hm).toRingHom
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hx
    change p.map e = (X - C x) * q at hq
    have hqm : q.Monic := (monic_X_sub_C x).of_mul_monic_left (hq ▸ hp.map e)
    rcases q.natDegree.eq_zero_or_pos with hqz|hqz
    · refine ⟨m,hm,?_⟩
      rw [hq,eq_C_of_natDegree_eq_zero hqz]
      exact (Splits.X_sub_C _).mul (Splits.C _)
    have hs : q.natDegree < d := by
      rw [← hp.natDegree_map e, hq, (monic_X_sub_C x).natDegree_mul hqm, natDegree_X_sub_C] at hd
      omega
    have hnc : NormalCrossings (p.map e).discr := by
      rw [monic_discr_map hp]
      exact ho.expand hm
    rw [hq,mul_comm] at hnc
    have hqo := hnc.of_dvd (monic_discr_dvd_mul hqm (monic_X_sub_C x) hqz
      (by rw [natDegree_X_sub_C]; exact Nat.one_pos))
    obtain ⟨k,hk,hsplit⟩ := ih q.natDegree hs q hqm hqo rfl
    refine ⟨k*m,mul_ne_zero hk hm,?_⟩
    have hc : (MvPowerSeries.expand (k*m) (mul_ne_zero hk hm)).toRingHom =
        (MvPowerSeries.expand k hk).toRingHom.comp e :=
      RingHom.ext (MvPowerSeries.expand_mul k hk m hm)
    rw [hc,← Polynomial.map_map,hq,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C]
    exact (Splits.X_sub_C _).mul hsplit

end Schinzel.Toric
