module

public import Schinzel.IntermediateResultantDegree

@[expose] public section

/-!
# Eliminating a word of degree less than the cover degree

Over the fraction field the word is coprime to the defining equation.
The integral Bézout identity for the Sylvester determinant descends
this coprimality at the cost of a nonzero polynomial on the base.
The bound is linear in the chosen auxiliary degree.
-/

namespace Schinzel.Toric
open Polynomial

variable {K : Type*} [Field K] {d M D : ℕ} {P : Polynomial (Polynomial (K[X]))}

private theorem graph_resultant_ne_zero (he : P.natDegree = d)
    (hi : Irreducible (P.map (algebraMap _ (FractionRing (Polynomial (K[X]))))))
    {Q : Polynomial (Polynomial (K[X]))} (hq : Q ≠ 0) (hl : Q.natDegree < d) :
    P.resultant Q P.natDegree Q.natDegree ≠ 0 := by
  let φ := algebraMap (Polynomial (K[X])) (FractionRing (Polynomial (K[X])))
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hc : IsCoprime (P.map φ) (Q.map φ) := by
    apply hi.coprime_iff_not_dvd.mpr
    intro h
    have hd := natDegree_le_of_dvd h ((Polynomial.map_ne_zero_iff hinj).mpr hq)
    rw [natDegree_map_eq_of_injective hinj,natDegree_map_eq_of_injective hinj,he] at hd
    exact hl.not_ge hd
  have hr := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hinj,natDegree_map_eq_of_injective hinj,resultant_map_map] at hr
  exact fun h => hr (by rw [h,map_zero])

theorem graph_eliminate (hd : 2 ≤ d) (he : P.natDegree = d)
    (hi : Irreducible (P.map (algebraMap _ (FractionRing (Polynomial (K[X]))))))
    (hb : ∀ i j, ((P.coeff i).coeff j).natDegree ≤ D)
    {G : Fin d → Polynomial (K[X])} (hg : G ≠ 0) (hM : ∀ i j, ((G i).coeff j).natDegree ≤ M) :
    ∃ H : Polynomial (K[X]), H ≠ 0 ∧ (∀ j, (H.coeff j).natDegree ≤ d*M+d*D) ∧
      ∃ A C' : Polynomial (Polynomial (K[X])), A*P+C'*graphWord G = C H := by
  have hl := graphWord_degree G (by omega)
  have hw (i : ℕ) : YBound M ((graphWord G).coeff i) := by
    rcases lt_or_ge i d with h|h
    · rw [graphWord_coeff G ⟨i,h⟩]
      exact hM _
    rw [graphWord_coeff_of_le G h]
    exact YBound.zero _
  refine ⟨_,graph_resultant_ne_zero he hi (graphWord_ne_zero hg) hl,?_,?_⟩
  · intro j
    refine (YBound.resultant (D := D) hb hw j).trans ?_
    rw [he]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hl.le) _
  obtain ⟨A,C',_,_,hh⟩ := exists_mul_add_mul_eq_C_resultant P (graphWord G)
    le_rfl le_rfl (Or.inl (by omega))
  exact ⟨A,C',by rw [mul_comm A, mul_comm C',hh]⟩

end Schinzel.Toric
