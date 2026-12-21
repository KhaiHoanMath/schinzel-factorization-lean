module

public import Schinzel.ToricAJHensel
public import Schinzel.ToricAJInput

@[expose] public section

/-!
# The closed fibre of an irreducible local equation

An irreducible monic polynomial over the two-variable complete
local ring has just one residual root. Any nontrivial coprime
factorization of its reduction lifts in the two parameters in
succession. In characteristic zero the residual root is zero
when the next-to-leading coefficient vanishes.
-/

namespace Schinzel.Toric
open Polynomial Hensel

variable {L : Type*} [Field L]

private theorem pair_lift_false {P : (PowerSeries (PowerSeries L))[X]}
    {f g : L[X]} (hP : P.Monic) (hi : Irreducible P)
    (hf : f.Monic) (hg : g.Monic) (df : 0 < f.natDegree) (dg : 0 < g.natDegree)
    (he : (P.map PowerSeries.constantCoeff).map PowerSeries.constantCoeff = f*g)
    (hr : IsUnit (f.resultant g)) : False := by
  obtain ⟨a,b,ha,hb,hab,haf,hbg⟩ :=
    lift_factorization (hP.map _) hf hg df dg he hr
  rw [← haf,ha.natDegree_map] at df
  rw [← hbg,hb.natDegree_map] at dg
  have hu : IsUnit (a.resultant b) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,← resultant_map_map]
    rw [← ha.natDegree_map PowerSeries.constantCoeff,← hb.natDegree_map PowerSeries.constantCoeff,
      haf,hbg]
    exact hr
  obtain ⟨u,v,hu,hv,huv,hua,hvb⟩ := lift_factorization hP ha hb df dg hab.symm hu
  rw [← hua,hu.natDegree_map] at df
  rw [← hvb,hv.natDegree_map] at dg
  obtain h|h := (hP.irreducible_iff_natDegree.mp hi).2 u v hu hv huv
  · exact df.ne' h
  · exact dg.ne' h

theorem closed_pure_power [IsAlgClosed L] (p : Polynomial (MvPowerSeries (Option Unit) L))
    (hp : p.Monic) (hi : Irreducible p) (hd : 0 < p.natDegree) :
    ∃ a : L, p.map MvPowerSeries.constantCoeff = (X-C a)^p.natDegree := by
  let e := MvPowerSeries.optionEquivLeft Unit L
  let q := p.map e.toRingEquiv.toRingHom
  have hq : q.Monic := hp.map _
  have hiq : Irreducible q :=
    (MulEquiv.irreducible_iff (mapEquiv e.toRingEquiv).toMulEquiv).mpr hi
  let A := p.map MvPowerSeries.constantCoeff
  have hA : A.Monic := hp.map _
  have he : ((q.map PowerSeries.constantCoeff).map PowerSeries.constantCoeff) = A := by
    ext i
    rw [coeff_map,coeff_map,coeff_map,coeff_map]
    change PowerSeries.constantCoeff (PowerSeries.constantCoeff
      (MvPowerSeries.optionEquivLeft Unit L (p.coeff i))) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_coeToMvPowerSeries,MvPowerSeries.coeff_coeff_optionEquivLeft,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [show (Finsupp.single () 0).optionElim 0 = (0 : Option Unit →₀ ℕ) from
      seriesIndex_eq 0]
  have hdA : A.natDegree = p.natDegree := hp.natDegree_map _
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root A
    (natDegree_pos_iff_degree_pos.mp (hd.trans_eq hdA.symm)).ne'
  obtain ⟨g,hg,hg'⟩ := A.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hA.ne_zero a
  let f := (X-C a)^rootMultiplicity a A
  have hf : f.Monic := (monic_X_sub_C _).pow _
  have hgm : g.Monic := hf.of_mul_monic_left (hg ▸ hA)
  have df : f.natDegree = rootMultiplicity a A := by
    rw [show f = _ from rfl,natDegree_pow,natDegree_X_sub_C,mul_one]
  have hg1 : g = 1 := by
    by_contra hh
    exact pair_lift_false hq hiq hf hgm ((rootMultiplicity_pos hA.ne_zero).mpr ha |>.trans_eq df.symm)
      (hgm.natDegree_pos.mpr hh) (he.trans hg)
      ((isUnit_resultant_iff_isCoprime hf).mpr
        ((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr hg').pow_left)
  rw [hg1,mul_one] at hg
  have hdeg : p.natDegree = rootMultiplicity a A := hdA.symm.trans ((congrArg natDegree hg).trans df)
  exact ⟨a,by rw [hdeg]; exact hg⟩

theorem centered_reducible [IsAlgClosed L] [CharZero L]
    (p : Polynomial (MvPowerSeries (Option Unit) L)) (hp : p.Monic)
    (hd : 2 ≤ p.natDegree) (hz : p.nextCoeff = 0)
    (hu : ∃ i < p.natDegree, IsUnit (p.coeff i)) : ¬ Irreducible p := by
  intro hi
  obtain ⟨a,ha⟩ := closed_pure_power p hp hi (by omega)
  have he := congrArg nextCoeff ha
  rw [nextCoeff_map_of_leadingCoeff_ne_zero _ (by rw [hp.leadingCoeff,map_one]; exact one_ne_zero),
    hz,map_zero,(monic_X_sub_C _).nextCoeff_pow,nextCoeff_X_sub_C,nsmul_eq_mul] at he
  have ha₀ : a = 0 := neg_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left
    (Nat.cast_ne_zero.mpr (by omega)))
  obtain ⟨i,hi,hu⟩ := hu
  have hne := (hu.map MvPowerSeries.constantCoeff).ne_zero
  apply hne
  rw [← coeff_map,ha,ha₀,map_zero,sub_zero,coeff_X_pow]
  simp [hi.ne]

end Schinzel.Toric
