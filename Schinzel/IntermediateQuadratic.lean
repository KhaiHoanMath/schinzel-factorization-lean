module

public import Schinzel.IntermediateLocalAJ
public import Mathlib.RingTheory.Polynomial.SmallDegreeVieta

@[expose] public section

/-!
# A quadratic normal crossing has a sheet on the double cover
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial

lemma quadratic_sheet {R S : Type*} [CommRing R] [Nontrivial R]
    [CommRing S] [IsDomain S] (φ : R →+* S) (hu : IsUnit (2:S))
    {p : R[X]} (hm : p.Monic) (hd : p.natDegree = 2)
    {x : S} (hx : x^2 = φ p.discr) : ∃ f, (p.map φ).IsRoot f := by
  have hd' : p.degree = 2 := by rw [degree_eq_natDegree hm.ne_zero,hd,Nat.cast_two]
  have he : p.coeff 2 = 1 := hd ▸ hm.coeff_natDegree
  let b := φ (p.coeff 1)
  let c := φ (p.coeff 0)
  obtain ⟨a,ha⟩ := hu.exists_right_inv
  let f := a*(x-b)
  have hf : 2*f + b = x := by
    change 2*(a*(x-b)) + b = x
    rw [← mul_assoc,ha,one_mul,sub_add_cancel]
  rw [discr_of_degree_eq_two hd',he,mul_one,map_sub,map_mul,map_pow,show φ 4 = 4 by
    rw [show (4:R) = 1+1+1+1 by ring,map_add,map_add,map_add,map_one]; ring] at hx
  have hs : f^2 + b*f + c = 0 := by
    apply mul_left_cancel₀ (show (4:S) ≠ 0 by
      rw [show (4:S) = 2*2 by ring]
      exact mul_ne_zero hu.ne_zero hu.ne_zero)
    rw [mul_zero]
    calc
      _ = (2*f+b)^2 - (b^2-4*c) := by ring
      _ = 0 := by rw [hf,hx]; exact sub_self _
  refine ⟨f,?_⟩
  rw [Polynomial.IsRoot.def,eq_quadratic_of_degree_le_two hd'.le,he]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
    eval_add,eval_mul,eval_pow,eval_X,eval_C,map_one,one_mul]
  exact hs

end Schinzel.Toric
