module

public import Schinzel.ToricTransverseEuler

@[expose] public section

/-!
# A transverse polynomial parameter

Clear the Laurent equation A and subsequently clear the quotient in
the divisibility of a power of A by the branch equation. Both operations
cost only Laurent units, which have nonzero value on the central graph.
This gives one polynomial parameter for the change of variables in the
completed local ring.
-/

namespace Schinzel.Toric
open Polynomial

variable {K : Type*} [Field K] {q : Polynomial (Laurent K 2)}
  {P : Polynomial (Polynomial (K[X]))} {A : Laurent K 2} {B k : ℕ}

private theorem clear_torus (A : Laurent K 2) :
    ∃ p s : Polynomial (K[X]), IsUnit (cornerBase s) ∧ cornerBase p = A * cornerBase s := by
  obtain ⟨a,s,hs,ha⟩ := bivariate_denominator A
  refine ⟨Bivariate.swap a,Bivariate.swap s,?_,?_⟩
  · rwa [cornerBase_apply,Bivariate.swap_swap_apply]
  · rwa [cornerBase_apply,cornerBase_apply,Bivariate.swap_swap_apply,Bivariate.swap_swap_apply]

theorem corner_clear_divisor {a b : Polynomial (K[X])} (h : cornerBase a ∣ cornerBase b) :
    ∃ u : Polynomial (K[X]), IsUnit (cornerBase u) ∧ a ∣ b*u := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨p,s,hs,hp⟩ := clear_torus r
  refine ⟨s,hs,p,cornerBase_injective ?_⟩
  rw [map_mul,map_mul,hp,hr,mul_assoc]

variable [CharZero K]

private theorem graph_res (hm : P.Monic) (B : ℕ) :
    (P.map (graphSubstitution B)).resultant (P.map (graphSubstitution B)).derivative =
      graphSubstitution B (P.resultant P.derivative) := by
  rw [natDegree_derivative,natDegree_derivative,hm.natDegree_map,derivative_map,
    resultant_map_map]

theorem OrdinaryModel.corner_dvd (h : OrdinaryModel q P) :
    cornerBase (P.resultant P.derivative) ∣ branch q := by
  obtain ⟨hp,m,hm,he⟩ := h
  have hr : cornerBase (P.resultant P.derivative) = branch (P.map cornerBase) := by
    unfold branch
    rw [derivative_map,natDegree_map_eq_of_injective cornerBase_injective,
      natDegree_map_eq_of_injective cornerBase_injective,resultant_map_map]
  rw [hr,he,branch_scale]
  exact (associated_unit_mul_left _ _ (hm.pow _)).dvd

theorem OrdinaryModel.transverse (h : OrdinaryModel q P)
    (hk : ∃ k : ℕ, branch q ∣ A^k) {x : (AlgebraicClosure K)ˣ}
    (hx : LaurentPolynomial.eval₂ (algebraMap K _) x (spec (slope B) A) = 0)
    (he : LaurentPolynomial.eval₂ (algebraMap K _) x
      (spec (slope B) (euler (line (slope B)) A)) ≠ 0) :
    ∃ H : Polynomial (K[X]), aeval (x : AlgebraicClosure K) (H.coeff 0) = 0 ∧
      aeval (x : AlgebraicClosure K) (H.coeff 0).derivative ≠ 0 ∧
      ∃ m : ℕ, ∃ U : Polynomial (K[X]), aeval (x : AlgebraicClosure K) (U.coeff 0) ≠ 0 ∧
        (P.map (graphSubstitution B)).resultant (P.map (graphSubstitution B)).derivative ∣
          H^m * U := by
  obtain ⟨k,hk⟩ := hk
  obtain ⟨p,s,hs,hp⟩ := clear_torus A
  obtain ⟨hx',he'⟩ := graph_simple hs hp hx he
  have hc : cornerBase (P.resultant P.derivative) ∣ cornerBase (p^k) := by
    rw [map_pow,hp,mul_pow]
    exact dvd_mul_of_dvd_left (h.corner_dvd.trans hk) _
  obtain ⟨u,hu,hd⟩ := corner_clear_divisor hc
  refine ⟨graphSubstitution B p,hx',he',k,graphSubstitution B u,graph_value_unit x B hu,?_⟩
  rw [graph_res h.1,← map_pow,← map_mul]
  exact _root_.map_dvd _ hd

end Schinzel.Toric
