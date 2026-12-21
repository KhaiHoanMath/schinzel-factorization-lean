module

public import Schinzel.IntermediateIrreducibleAJ

@[expose] public section

/-!
# Centering a local equation

Translation by minus the mean of the formal roots removes the term of
degree one less than the leading degree. It changes neither the degree
nor the discriminant, and commutes with each simultaneous expansion.
-/

namespace Schinzel.Toric
open Polynomial

variable {R : Type*} [CommRing R] {p : R[X]}

lemma nextCoeff_taylor (hm : p.Monic) (hd : 0 < p.natDegree) (r : R) :
    (taylor r p).nextCoeff = p.nextCoeff + p.natDegree * r := by
  have ht : 0 < (taylor r p).natDegree := by rwa [natDegree_taylor]
  have he : (hasseDeriv (p.natDegree-1) p).natDegree < 2 := by
    have := natDegree_hasseDeriv_le p (p.natDegree-1)
    omega
  rw [nextCoeff_of_natDegree_pos ht,nextCoeff_of_natDegree_pos hd,natDegree_taylor,
    taylor_coeff,eval_eq_sum_range' he,Finset.sum_range_succ,Finset.sum_range_one,
    hasseDeriv_coeff,hasseDeriv_coeff,zero_add,show 1+(p.natDegree-1) = p.natDegree by omega,
    Nat.choose_self,Nat.choose_symm hd,Nat.choose_one_right,hm.coeff_natDegree,
    Nat.cast_one,one_mul,mul_one,pow_zero,pow_one,mul_one]

lemma monic_discr_taylor [IsDomain R] [CharZero R] (hm : p.Monic)
    (hd : 0 < p.natDegree) (r : R) : (taylor r p).discr = p.discr := by
  have ht : 0 < (taylor r p).natDegree := by rwa [natDegree_taylor]
  have hr := resultant_taylor p p.derivative r
  rw [taylor_derivative,natDegree_derivative,natDegree_derivative,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp ht),
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hd),leadingCoeff_taylor,
    natDegree_taylor,hm.leadingCoeff,mul_one] at hr
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hr

variable {L : Type*} [Field L] [CharZero L]

theorem centered_enough {p : Polynomial (MvPowerSeries (Option Unit) L)}
    (hm : p.Monic) (hi : Irreducible p) (hd : 3 ≤ p.natDegree)
    (ho : NormalCrossings p.discr)
    (h : ∀ q : Polynomial (MvPowerSeries (Option Unit) L), q.Monic → Irreducible q →
      q.natDegree = p.natDegree → NormalCrossings q.discr → q.nextCoeff = 0 → SeriesRoot q) :
    SeriesRoot p := by
  let _ : IsDomain (MvPowerSeries (Option Unit) L) := NoZeroDivisors.to_isDomain _
  let _ := charZero_of_injective_algebraMap
    (show Function.Injective (algebraMap L (MvPowerSeries (Option Unit) L)) from
      MvPowerSeries.C_injective)
  have hu : IsUnit (p.natDegree : MvPowerSeries (Option Unit) L) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,map_natCast,isUnit_iff_ne_zero,Nat.cast_ne_zero]
    omega
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  let r := b * -p.nextCoeff
  have hc : (taylor r p).nextCoeff = 0 := by
    rw [nextCoeff_taylor hm (by omega)]
    unfold r
    rw [← mul_assoc,hb,one_mul,add_neg_cancel]
  have hq : (taylor r p).Monic := by rw [Monic,leadingCoeff_taylor,hm.leadingCoeff]
  have ho' : NormalCrossings (taylor r p).discr := by
    rwa [monic_discr_taylor hm (by omega)]
  obtain ⟨m,hm',x,hx⟩ := h _ hq (hi.map (taylorEquiv r)) (natDegree_taylor _ _) ho' hc
  rw [map_taylor,Polynomial.IsRoot.def,taylor_eval] at hx
  exact ⟨m,hm',_,hx⟩

theorem IrreducibleLocalAJ.of_centered
    (h : ∀ p : Polynomial (MvPowerSeries (Option Unit) L), p.Monic → Irreducible p →
      3 ≤ p.natDegree → NormalCrossings p.discr → p.nextCoeff = 0 → SeriesRoot p) :
    IrreducibleLocalAJ L := by
  intro p hm hi hd ho _
  exact centered_enough hm hi hd ho fun q hq hqi he => h q hq hqi (he.symm ▸ hd)

end Schinzel.Toric
