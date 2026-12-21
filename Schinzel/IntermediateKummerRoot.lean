module

public import Schinzel.IntermediateIrreducibleAJ

@[expose] public section

/-!
# Ramified Kummer equations in arbitrary degree

For a binomial the constant coefficient divides the discriminant.
The normal crossing property therefore passes to the radicand,
and one common power substitution supplies a root.
-/

namespace Schinzel.Toric
open Polynomial

lemma radicand_dvd_discr {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 2 ≤ n) (a : R) : a ∣ (X^n - C a).discr := by
  let p := X^n - C a
  have hd : p.natDegree = n := natDegree_X_pow_sub_C a
  have hp : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (hd.symm ▸ (by omega : 0 < n))
  have hm : p.Monic := monic_X_pow_sub_C _ (by omega)
  have hv : a ∣ p.resultant p.derivative p.natDegree (p.natDegree-1) := by
    have h0 : p.coeff 0 = -a := by
      simp [p,coeff_X_pow,show 0 ≠ n by omega]
    have he : p.derivative = C (n:R) * X^(n-1) := by
      rw [show p = X^n - C a from rfl,derivative_sub,derivative_C,sub_zero,derivative_X_pow]
    rw [he,hd,resultant_C_mul_right,resultant_X_pow_right _ _ _ hd.le,h0]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_pow (dvd_neg.mpr dvd_rfl) (by omega)) _) _
  rw [resultant_deriv hp,hm.leadingCoeff,mul_one] at hv
  exact (isUnit_one.neg.pow _).dvd_mul_left.mp hv

theorem kummer_seriesRoot {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    {n : ℕ} (hn : 2 ≤ n) (a : MvPowerSeries (Option Unit) L)
    (h : NormalCrossings (X^n - C a).discr) : SeriesRoot (X^n - C a) := by
  have hpos : n ≠ 0 := by omega
  obtain ⟨v,u,hu,he⟩ := h.of_dvd (radicand_dvd_discr hn a)
  obtain ⟨x,hx⟩ := exists_crossing_root hpos v hu
  rw [← he] at hx
  refine ⟨n,hpos,x,?_⟩
  rw [Polynomial.IsRoot.def,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,
    eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
  exact hx

end Schinzel.Toric
