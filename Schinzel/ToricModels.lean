module

public import Schinzel.ToricCornerBase
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section

/-!
# A monic polynomial model at the corner

A common monomial denominator of the lower coefficients also clears
them after scaling the roots. As a unit on the torus it does not alter
the degree or the splitting problem there.
-/

namespace Schinzel.Toric
open Polynomial Finset

variable {K : Type*} [Field K] {q : Polynomial (Laurent K 2)}
  {P : Polynomial (Polynomial (K[X]))}

def OrdinaryModel (q : Polynomial (Laurent K 2)) (P : Polynomial (Polynomial (K[X]))) : Prop :=
  P.Monic ∧ ∃ m : Laurent K 2, IsUnit m ∧ P.map cornerBase = q.scaleRoots m

theorem OrdinaryModel.natDegree (h : OrdinaryModel q P) : P.natDegree = q.natDegree := by
  obtain ⟨_,m,_,he⟩ := h
  rw [← natDegree_map_eq_of_injective cornerBase_injective P,he,natDegree_scaleRoots]

private theorem corner_denominator (x : Laurent K 2) :
    ∃ A S : Polynomial (K[X]), IsUnit (cornerBase S) ∧ cornerBase A = x * cornerBase S := by
  obtain ⟨a,s,hs,ha⟩ := bivariate_denominator x
  refine ⟨Bivariate.swap a,Bivariate.swap s,?_,?_⟩
  · rwa [cornerBase_apply,Bivariate.swap_swap_apply]
  · rwa [cornerBase_apply,cornerBase_apply,Bivariate.swap_swap_apply,Bivariate.swap_swap_apply]

private theorem corner_prod_unit (s : Finset ℕ) (g : ℕ → Polynomial (K[X]))
    (hg : ∀ i, IsUnit (cornerBase (g i))) :
    IsUnit (cornerBase (∏ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,map_mul]
    exact (hg i).mul ih

theorem exists_ordinaryModel (hq : q.Monic) : ∃ P, OrdinaryModel q P := by
  choose A S hu ha using fun i => corner_denominator (q.coeff i)
  let d := q.natDegree
  let g := ∏ i ∈ range d, S i
  let m := cornerBase g
  have hl : q.scaleRoots m ∈ lifts cornerBase := by
    refine (lifts_iff_coeff_lifts _).mpr fun i => ?_
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i d with hi|hi|hi
    · let s := ∏ j ∈ (range d).erase i, S j
      have hg : S i * s = g := mul_prod_erase _ _ (mem_range.mpr hi)
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
        (show q.natDegree - i ≠ 0 from Nat.sub_ne_zero_of_lt hi)
      refine ⟨A i * s * g^k,?_⟩
      rw [map_mul,map_mul,map_pow,ha,hk,pow_succ',← mul_assoc]
      rw [mul_assoc (q.coeff i),← map_mul,hg]
    · refine ⟨1,?_⟩
      change i = q.natDegree at hi
      rw [hi,Nat.sub_self,pow_zero,mul_one,hq.coeff_natDegree,map_one]
    · exact ⟨0,by rw [coeff_eq_zero_of_natDegree_lt hi,zero_mul,map_zero]⟩
  obtain ⟨P,hP⟩ := (mem_lifts _).mp hl
  refine ⟨P,monic_of_injective cornerBase_injective ?_,m,corner_prod_unit _ _ hu,hP⟩
  rw [hP,Monic,leadingCoeff,natDegree_scaleRoots,coeff_scaleRoots,hq.coeff_natDegree,
    Nat.sub_self,pow_zero,one_mul]

end Schinzel.Toric
