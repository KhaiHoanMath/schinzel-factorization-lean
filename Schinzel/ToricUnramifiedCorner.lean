module

public import Schinzel.ToricCornerSimple
public import Schinzel.IntermediateBoundedSheet

@[expose] public section

/-!
# A sufficient condition for a corner sheet without ramification

The test polynomial is obtained by taking the constant term in
each of the two base variables. It may have multiple roots provided
there is also a simple one.
-/

namespace Schinzel.Toric
open Polynomial

variable {K L : Type*} [Field K] [Field L] (ι : K →+* L)
  {P : Polynomial (Polynomial (K[X]))}

theorem cornerFibre_coeff (P : Polynomial (Polynomial (K[X]))) (i : ℕ) :
    (cornerFibre ι P).coeff i = ι (((P.coeff i).coeff 0).coeff 0) := by
  simp only [cornerFibre,coeff_map,formalSeries,RingHom.comp_apply,coe_mapRingHom,
    coeToPowerSeries.ringHom_apply,constantCoeff_coe]

theorem hasRamifiedSheet_of_formal {f : PowerSeries (PowerSeries L)}
    (h : (P.map (formalSeries ι)).IsRoot f) : HasRamifiedSheet ι P := by
  let e := MvPowerSeries.optionEquivLeft Unit L
  let g := e.symm f
  have he : e.toRingEquiv.toRingHom g = f := e.apply_symm_apply _
  refine ⟨1,one_ne_zero,g,?_⟩
  have hid : (MvPowerSeries.expand (σ := Option Unit) (R := L) 1 one_ne_zero).toRingHom =
      RingHom.id _ := RingHom.ext fun x => MvPowerSeries.expand_one_apply x
  rw [hid,Polynomial.map_id,Polynomial.IsRoot.def]
  have hi : Function.Injective e.toRingEquiv.toRingHom := e.injective
  apply hi
  rw [← eval_map_apply,he,Polynomial.map_map,show e.toRingEquiv.toRingHom.comp
    (localSeries ι) = formalSeries ι from localSeries_formal _,map_zero]
  exact h

theorem hasRamifiedSheet_of_simple (hm : P.Monic) {x : L}
    (hx : (cornerFibre ι P).IsRoot x) (hd : (cornerFibre ι P).derivative.eval x ≠ 0) :
    HasRamifiedSheet ι P := by
  obtain ⟨f,hf,_⟩ := formal_root_of_simple ι hm hx hd
  exact hasRamifiedSheet_of_formal ι hf

theorem hasRamifiedSheet_of_separable [IsAlgClosed L] (hm : P.Monic) (hn : 0 < P.natDegree)
    (hs : (cornerFibre ι P).Separable) : HasRamifiedSheet ι P := by
  have he : (cornerFibre ι P).natDegree = P.natDegree := by
    unfold cornerFibre
    rw [((hm.map _).map _).natDegree_map,(hm.map _).natDegree_map,hm.natDegree_map]
  have hpos : 0 < (cornerFibre ι P).degree :=
    natDegree_pos_iff_degree_pos.mp (he.symm ▸ hn)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hpos.ne'
  refine hasRamifiedSheet_of_simple ι hm hx ?_
  intro h
  obtain ⟨u,v,hu⟩ := (separable_def _).mp hs
  change (cornerFibre ι P).eval x = 0 at hx
  have hh := congrArg (eval x) hu
  rw [eval_add,eval_mul,eval_mul,hx,h,mul_zero,mul_zero,zero_add,eval_one] at hh
  exact zero_ne_one hh

end Schinzel.Toric
