module

public import Schinzel.ToricClosedContacts

@[expose] public section

/-!
# A polynomial of bounded degree in the integral generator
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial

variable {K : Type*} [Field K] {d : ℕ}

def graphWord (G : Fin d → Polynomial (K[X])) : Polynomial (Polynomial (K[X])) :=
  ∑ i, Polynomial.monomial i.val (G i)

theorem graphWord_coeff (G : Fin d → Polynomial (K[X])) (i : Fin d) :
    (graphWord G).coeff i.val = G i := by
  rw [graphWord,finsetSum_coeff,Finset.sum_eq_single i,coeff_monomial,Finsupp.single_eq_same]
  · exact fun j _ hji => by rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (fun h => hji (Fin.ext h))]
  · simp

theorem graphWord_coeff_of_le (G : Fin d → Polynomial (K[X])) {i : ℕ} (hi : d ≤ i) :
    (graphWord G).coeff i = 0 := by
  rw [graphWord,finsetSum_coeff]
  exact Finset.sum_eq_zero fun j _ => by
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right ((j.isLt.trans_le hi).ne)]

theorem graphWord_ne_zero {G : Fin d → Polynomial (K[X])} (hg : G ≠ 0) :
    graphWord G ≠ 0 := by
  intro h
  exact hg (funext fun i => by rw [← graphWord_coeff G i, h]; rfl)

theorem graphWord_degree (G : Fin d → Polynomial (K[X])) (hd : 0 < d) :
    (graphWord G).natDegree < d := by
  suffices (graphWord G).natDegree ≤ d-1 by omega
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => graphWord_coeff_of_le G (by omega)

end Schinzel.Toric
