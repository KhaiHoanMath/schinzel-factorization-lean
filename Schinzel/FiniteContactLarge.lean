module

public import Schinzel.FiniteContactImplicit

@[expose] public section

/-!
# Detecting an approximate critical point

The coefficient computation is exact modulo X^(n+1). If a coefficient
of F(X,0) in degree k reaches A, one of the first k coefficients of
F_X(X,Y(X)) reaches A times the absolute value of k factorial. A root
in a small disc follows from the corresponding inequality at zero.
-/

namespace Schinzel.FiniteContact

open Polynomial

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
  {F : Polynomial K[X]} {Y : K[X]} {n k : ℕ} {A ρ : ℝ}

include hv

theorem stage_large (hf : Normal v F) (h : Stage v F Y n)
    (hk : k ≤ n) (hpos : 0 < A) (hc : A ≤ v ((F.coeff 0).coeff k)) :
    ∃ i < k, A * v (k.factorial:K) ≤ v (((dx F).eval Y).coeff i) := by
  have hzero (i : ℕ) (hi : i ≤ n) : (F.eval Y).coeff i = 0 :=
    X_pow_dvd_iff.mp h.residual i (by omega)
  have hlarge : A ≤ v ((Y * F.divX.eval Y).coeff k) := by
    have he := hzero k hk
    rw [eval_divX,coeff_add] at he
    rw [mul_comm,eq_neg_of_add_eq_zero_left he,v.map_neg]
    exact hc
  obtain ⟨l,hl,hl'⟩ := large_factor hv (hf.integral.divX.subst hv h.integral) hlarge
  have hlpos : 0 < l := Nat.pos_of_ne_zero (by
    intro he
    rw [he,h.zero,map_zero] at hl'
    exact hpos.not_ge hl')
  have hd : A * v (k.factorial:K) ≤ v (Y.derivative.coeff (l-1)) :=
    (mul_le_mul_of_nonneg_left (factorial_bound hv hlpos hl) hpos.le).trans
      (derivative_large hlpos hl')
  have hu : v ((F.derivative.eval Y).coeff 0) = 1 := by
    rw [centre_eval _ h.zero,coeff_derivative]
    simp [hf.unitY]
  obtain ⟨i,hi,hi'⟩ := large_times_unit hv (hf.integral.dy hv |>.subst hv h.integral) hu hd
  have he : ((F.eval Y).derivative).coeff i = 0 := by
    rw [coeff_derivative,hzero _ (by omega),zero_mul]
  rw [chain_rule,coeff_add] at he
  refine ⟨i,by omega,?_⟩
  rw [eq_neg_of_add_eq_zero_left he,v.map_neg]
  exact hi'

/-- Evaluate a polynomial in the two variables. -/
noncomputable def atPoint (F : Polynomial K[X]) (x y : K) :=
  F.eval₂ (evalRingHom x) y

omit hv in
theorem atPoint_graph (F : Polynomial K[X]) (Y : K[X]) (x : K) :
    atPoint F x (Y.eval x) = (F.eval Y).eval x :=
  eval₂_at_apply (evalRingHom x) Y

/-- An arbitrarily high order approximate common zero, with exact
vanishing of F_X. No limiting or convergence assumption on K is used. -/
theorem approximate_critical [IsAlgClosed K] (hf : Normal v F)
    (hpos : 0 < A) (hc : A ≤ v ((F.coeff 0).coeff k))
    (hr : 0 < ρ) (hr' : ρ < 1)
    (hsmall : v ((dx F).coeff 0 |>.coeff 0) < A * v (k.factorial:K) * ρ ^ (k-1))
    (N : ℕ) :
    ∃ x y : K, v x ≤ ρ ∧ v y ≤ ρ ∧ atPoint (dx F) x y = 0 ∧
      v (atPoint F x y) ≤ ρ ^ N := by
  obtain ⟨Y,h⟩ := stages hv hf (k+N)
  obtain ⟨i,hi,hlarge⟩ := stage_large hv hf h (by omega) hpos hc
  have hle : v (((dx F).eval Y).coeff 0) < v (((dx F).eval Y).coeff i) * ρ ^ i := by
    rw [centre_eval _ h.zero]
    exact hsmall.trans_le (mul_le_mul hlarge
      (pow_le_pow_of_le_one hr.le hr'.le (by omega)) (pow_nonneg hr.le _) (v.nonneg _))
  obtain ⟨x,hx,hx'⟩ := root_in_disc hv (IsAlgClosed.splits _) hr hle
  refine ⟨x,Y.eval x,hx'.le,?_,(atPoint_graph _ _ _).trans hx,?_⟩
  · have hy := h.integral.eval_order hv hr'.le hx'.le (d := 1)
      (by rw [pow_one,X_dvd_iff,h.zero])
    rwa [pow_one] at hy
  · rw [atPoint_graph]
    exact ((hf.integral.subst hv h.integral).eval_order hv hr'.le hx'.le h.residual).trans
      (pow_le_pow_of_le_one hr.le hr'.le (by omega))

end Schinzel.FiniteContact
