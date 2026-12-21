module

public import Schinzel.ToricAJHensel
public import Schinzel.ToricAJCenter
public import Schinzel.IntermediateSlopeNormalize

@[expose] public section

/-!
# The first Newton step for a single parameter

In one variable every nonempty set of projected exponents has a
minimum. Clearing the bounded denominators reduces this statement
to well-ordering. After normalization, centering ensures that the
special fibre has two distinct points. Hence the polynomial factors.
-/

namespace Schinzel.Toric.Puiseux
open Polynomial Hensel

variable {L : Type*} [Field L]

private theorem pair_lift_false {P : (PowerSeries L)[X]}
    {f g : L[X]} (hP : P.Monic) (hi : Irreducible P)
    (hf : f.Monic) (hg : g.Monic) (df : 0 < f.natDegree) (dg : 0 < g.natDegree)
    (he : P.map PowerSeries.constantCoeff = f*g)
    (hr : IsUnit (f.resultant g)) : False := by
  obtain ⟨a,b,ha,hb,hab,haf,hbg⟩ := lift_factorization hP hf hg df dg he hr
  rw [← haf,ha.natDegree_map] at df
  rw [← hbg,hb.natDegree_map] at dg
  obtain h|h := (hP.irreducible_iff_natDegree.mp hi).2 a b ha hb hab
  · exact df.ne' h
  · exact dg.ne' h

private theorem closed_pure_power [IsAlgClosed L] (p : Polynomial (PowerSeries L))
    (hp : p.Monic) (hi : Irreducible p) (hd : 0 < p.natDegree) :
    ∃ a : L, p.map PowerSeries.constantCoeff = (X-C a)^p.natDegree := by
  let A := p.map PowerSeries.constantCoeff
  have hA : A.Monic := hp.map _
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
    exact pair_lift_false hp hi hf hgm ((rootMultiplicity_pos hA.ne_zero).mpr ha |>.trans_eq df.symm)
      (hgm.natDegree_pos.mpr hh) hg
      ((isUnit_resultant_iff_isCoprime hf).mpr
        ((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr hg').pow_left)
  rw [hg1,mul_one] at hg
  have hdeg : p.natDegree = rootMultiplicity a A := hdA.symm.trans ((congrArg natDegree hg).trans df)
  exact ⟨a,by rw [hdeg]; exact hg⟩

theorem centered_reducible [IsAlgClosed L] [CharZero L]
    (p : Polynomial (PowerSeries L)) (hp : p.Monic)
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
  have hne := (hu.map PowerSeries.constantCoeff).ne_zero
  apply hne
  rw [← coeff_map,ha,ha₀,map_zero,sub_zero,coeff_X_pow]
  simp [hi.ne]



theorem first (p : Polynomial (PowerSeries L)) (hp : p.Monic)
    (hne : p ≠ X^p.natDegree) : LeastSlope (σ := Unit) p := by
  classical
  have hex : ∃ i < p.natDegree, ∃ n : Unit →₀ ℕ,
      MvPowerSeries.coeff n (p.coeff i) ≠ 0 := by
    by_contra! h
    apply hne
    ext i : 2
    rw [coeff_X_pow]
    rcases lt_trichotomy i p.natDegree with hi|hi|hi
    · rw [ite_eq_right hi.ne]
      exact MvPowerSeries.ext fun n => (h i hi n).trans (map_zero _).symm
    · rw [hi,ite_eq_left rfl,hp.coeff_natDegree]
    · rw [ite_eq_right hi.ne',coeff_eq_zero_of_natDegree_lt hi]
  let a := p.natDegree.factorial
  have rat (i : ℕ) (hi : i < p.natDegree) (n : Unit →₀ ℕ) :
      ∃ k, k * (p.natDegree-i) = a * n () := by
    have hd : p.natDegree-i ∣ a := Nat.dvd_factorial (by omega) (Nat.sub_le _ _)
    obtain ⟨k,hk⟩ := hd.trans (dvd_mul_right a (n ()))
    exact ⟨k,(mul_comm _ _).trans hk.symm⟩
  have hb : ∃ k, ∃ i < p.natDegree, ∃ n : Unit →₀ ℕ,
      MvPowerSeries.coeff n (p.coeff i) ≠ 0 ∧ k * (p.natDegree-i) = a * n () := by
    obtain ⟨i,hi,n,hn⟩ := hex
    obtain ⟨k,hk⟩ := rat i hi n
    exact ⟨k,i,hi,n,hn,hk⟩
  obtain ⟨i,hi,n,hn,hk⟩ := Nat.find_spec hb
  refine ⟨i,hi,n,hn,fun j hj e he u => ?_⟩
  cases u
  obtain ⟨t,ht⟩ := rat j hj e
  have hle := Nat.find_min' hb ⟨j,hj,e,he,ht⟩
  simp only [Finsupp.smul_apply,smul_eq_mul]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a from Nat.factorial_pos _)
  calc
    a * ((p.natDegree-j)*n ()) = (p.natDegree-j)*(Nat.find hb * (p.natDegree-i)) := by
      rw [hk,mul_left_comm]
    _ ≤ (p.natDegree-j)*(t*(p.natDegree-i)) := by gcongr
    _ = (p.natDegree-i)*(t*(p.natDegree-j)) := by ac_rfl
    _ = a * ((p.natDegree-i)*e ()) := by rw [ht,mul_left_comm]

end Schinzel.Toric.Puiseux
