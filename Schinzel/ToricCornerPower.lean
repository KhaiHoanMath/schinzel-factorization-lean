module

public import Schinzel.ToricModels
public import Schinzel.IntermediateSeriesPower

@[expose] public section

/-!
# Ordinary models on the scalar covers
-/

namespace Schinzel.Toric
open Polynomial Matrix
open scoped Matrix

variable {K : Type*} [Field K] {q : Polynomial (Laurent K 2)}
  {P : Polynomial (Polynomial (K[X]))}

theorem cornerBase_power (j : ℕ) :
    (cornerBase (K := K)).comp (cornerPower j) = (pull (scale 2 j)).comp cornerBase := by
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun x => ?_) ?_) ?_
  · simp only [RingHom.comp_apply,cornerPower_C_C,cornerBase_C_C,pull_single,scale,
      vecMul_smul,vecMul_one]
    have h : (![0,0] : Vec 2) = 0 := by funext i; fin_cases i <;> rfl
    rw [h,smul_zero]
  · simp only [RingHom.comp_apply,cornerPower_C_X,map_pow,cornerBase_C_X,pull_single,
      scale,vecMul_smul,vecMul_one,AddMonoidAlgebra.single_pow,one_pow,Nat.cast_smul_eq_nsmul]
  · simp only [RingHom.comp_apply,cornerPower_X,map_pow,cornerBase_X,pull_single,
      scale,vecMul_smul,vecMul_one,AddMonoidAlgebra.single_pow,one_pow,Nat.cast_smul_eq_nsmul]

theorem OrdinaryModel.monic (h : OrdinaryModel q P) : q.Monic := by
  obtain ⟨hp,m,_,he⟩ := h
  have h := hp.map cornerBase
  rw [he,Monic,leadingCoeff,natDegree_scaleRoots,coeff_scaleRoots,Nat.sub_self,
    pow_zero,mul_one,coeff_natDegree] at h
  exact h

theorem OrdinaryModel.power (h : OrdinaryModel q P) (j : ℕ) :
    OrdinaryModel (q.map (pull (scale 2 j))) (P.map (cornerPower j)) := by
  have hn := h.monic
  obtain ⟨hp,m,hm,he⟩ := h
  refine ⟨hp.map _,pull (scale 2 j) m,hm.map _,?_⟩
  rw [Polynomial.map_map,cornerBase_power,← Polynomial.map_map,he,map_scaleRoots]
  rw [hn.leadingCoeff,map_one]
  exact one_ne_zero

end Schinzel.Toric
