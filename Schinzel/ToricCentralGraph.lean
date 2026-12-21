module

public import Schinzel.ToricCornerBase

@[expose] public section

/-!
# The central fibre of the graph substitution

Setting the transverse parameter to zero is exactly the restriction
to the line of slope B. Nonvanishing of the specialized branch
polynomial therefore gives a separable central polynomial over K(y).
-/

namespace Schinzel.Toric
open Matrix Polynomial AddMonoidAlgebra
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}

theorem collapse_line (r : Vec n) (Q : Laurent K n) :
    RankOne.collapse (chartPull (lineMatrix r) Q) = spec r Q := by
  induction Q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
  | single v x =>
    rw [chartPull_single,RankOne.collapse,mapDomainRingEquiv_single,spec_single]
    rfl

theorem lineField_monomial {r v : Vec n} {i : ℕ}
    (h : v ⬝ᵥ r = (i:ℤ)) (x : K) :
    lineField r (single v x) = algebraMap K[X] (FractionRing K[X]) (C x * X^i) := by
  rw [lineField,RingHom.comp_apply,← innerFraction_coverCoefficient]
  apply congrArg innerFraction
  apply RankOne.collapse.injective
  rw [collapse_line,spec_single,coverCoefficient,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom,RingEquiv.apply_symm_apply,toLaurent_C_mul_X_pow,
    ← LaurentPolynomial.single_eq_C_mul_T]
  exact congrArg (fun z => AddMonoidAlgebra.single z x) h

theorem central_coefficients (B : ℕ) :
    (algebraMap K[X] (FractionRing K[X])).comp
      ((evalRingHom (0:K[X])).comp (graphSubstitution B)) =
    (lineField (slope B)).comp cornerBase := by
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun x => ?_) ?_) ?_
  · simp only [RingHom.comp_apply,graphSubstitution_C,coe_evalRingHom,eval_C,cornerBase_C_C]
    rw [lineField_monomial (i := 0) (by simp [dotProduct,Fin.sum_univ_two]),pow_zero,mul_one]
  · simp only [RingHom.comp_apply,graphSubstitution_C,coe_evalRingHom,eval_C,cornerBase_C_X]
    rw [lineField_monomial (i := 1) (by simp [slope,dotProduct,Fin.sum_univ_two]),map_one,
      pow_one,one_mul]
  · simp only [RingHom.comp_apply,graphSubstitution_X,coe_evalRingHom,eval_C,eval_mul,eval_add,
      eval_one,eval_X,cornerBase_X]
    rw [lineField_monomial (i := B) (by simp [slope,dotProduct,Fin.sum_univ_two]),map_one,
      one_mul,add_zero,mul_one]

theorem central_graph (B : ℕ) (P : Polynomial (Polynomial (K[X]))) :
    (((P.map (graphSubstitution B)).map (evalRingHom (0:K[X]))).map
      (algebraMap _ (FractionRing K[X]))) = (P.map cornerBase).map (lineField (slope B)) := by
  rw [Polynomial.map_map,Polynomial.map_map,Polynomial.map_map]
  exact congrArg (fun e => P.map e) (central_coefficients B)

theorem central_separable [CharZero K] {B : ℕ} {q : Polynomial (Laurent K 2)}
    (hm : q.Monic) (hd : 2 ≤ q.natDegree) (hn : spec (slope B) (branch q) ≠ 0) :
    (q.map (lineField (slope B))).Separable := by
  let _ := charZero_of_injective_algebraMap (algebraMap K (Laurent K 2)).injective
  have hb : lineField (slope B) (branch q) ≠ 0 := by
    rw [lineField,RingHom.comp_apply,map_ne_zero_iff _ innerFraction_injective]
    exact fun he => hn (by rw [← collapse_line,he,map_zero])
  by_contra hs
  have hq : q.map (lineField (slope B)) ≠ 0 :=
    ne_zero_of_natDegree_gt (lt_of_lt_of_le (by decide : 0 < 2)
      (hd.trans_eq (hm.natDegree_map _).symm))
  have hz := resultant_eq_zero_iff.mpr ⟨Or.inl hq,(separable_def _).not.mp hs⟩
  rw [natDegree_derivative,hm.natDegree_map,derivative_map,resultant_map_map] at hz
  unfold branch at hb
  rw [natDegree_derivative] at hb
  exact hb hz

end Schinzel.Toric
