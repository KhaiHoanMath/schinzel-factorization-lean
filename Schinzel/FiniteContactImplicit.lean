module

public import Schinzel.FiniteContactIntegral

@[expose] public section

/-!
# Polynomial approximations to the implicit curve

The outer polynomial variable is Y and the inner one X. For
F(0,0) = 0 and F_Y(0,0) = 1 the iteration Y ↦ Y − F(X,Y)
gains one order of vanishing at each step. Keeping only finite
polynomials works over the algebraic closure itself, before completion.
-/

noncomputable section
namespace Schinzel.FiniteContact

open Finset Polynomial

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
  {F : Polynomial K[X]} {Y : K[X]} {n : ℕ}

/-- The partial derivative in the first variable. -/
def dx (F : Polynomial K[X]) : Polynomial K[X] :=
  ∑ i ∈ range (F.natDegree+1), C (F.coeff i).derivative * X ^ i

theorem dx_coeff (F : Polynomial K[X]) (k : ℕ) : (dx F).coeff k = (F.coeff k).derivative := by
  rw [dx,finsetSum_coeff,sum_eq_single k]
  · rw [C_mul_X_pow_eq_monomial,coeff_monomial];simp
  · intro i _ hi
    rw [C_mul_X_pow_eq_monomial,coeff_monomial]
    simp [hi]
  · intro hk
    rw [coeff_eq_zero_of_natDegree_lt (show F.natDegree < k by
      simp only [mem_range] at hk; omega)]
    simp

theorem eval_dy (F : Polynomial K[X]) (Y : K[X]) :
    F.derivative.eval Y = ∑ i ∈ range (F.natDegree+1),
      F.coeff i * (i:K[X]) * Y ^ (i-1) := by
  conv => lhs; rw [F.as_sum_range_C_mul_X_pow,derivative_sum,eval_finsetSum]
  simp only [derivative_C_mul,derivative_X_pow,eval_mul,eval_C,eval_pow,eval_X,mul_assoc]

theorem chain_rule (F : Polynomial K[X]) (Y : K[X]) :
    (F.eval Y).derivative = (dx F).eval Y + Y.derivative * F.derivative.eval Y := by
  rw [eval_eq_sum_range,derivative_sum,dx,eval_finsetSum,eval_dy,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [derivative_mul,derivative_pow,eval_mul,eval_C,eval_pow,eval_X]
  simp only [map_natCast]
  ring

theorem eval_divX (F : Polynomial K[X]) (Y : K[X]) :
    F.eval Y = F.divX.eval Y * Y + F.coeff 0 := by
  conv => lhs; rw [← F.divX_mul_X_add, eval_add,eval_mul,eval_X,eval_C]

theorem centre_eval (F : Polynomial K[X]) (hy : Y.coeff 0 = 0) :
    (F.eval Y).coeff 0 = (F.coeff 0).coeff 0 := by
  rw [eval_divX,coeff_add,coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero Y,
    hy,mul_zero,zero_add]

/-- Coefficient integrality for a polynomial in two variables. -/
def Bounded₂ (v : AbsoluteValue K ℝ) (F : Polynomial K[X]) : Prop :=
  ∀ i, Bounded v (F.coeff i)

theorem Bounded₂.divX (hf : Bounded₂ v F) : Bounded₂ v F.divX :=
  fun _ => by rw [coeff_divX]; exact hf _

include hv

theorem Bounded₂.subst (hf : Bounded₂ v F) (hy : Bounded v Y) : Bounded v (F.eval Y) := by
  rw [eval_eq_sum_range]
  exact Bounded.sum hv _ fun i _ => (hf i).mul hv (hy.pow hv i)

theorem Bounded₂.dx (hf : Bounded₂ v F) : Bounded₂ v (dx F) := by
  intro i j
  rw [dx_coeff,coeff_derivative,← Nat.cast_succ,map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) (FiniteJet.integral_nat hv _)).trans (hf _ _)

theorem Bounded₂.dy (hf : Bounded₂ v F) : Bounded₂ v F.derivative := by
  intro i
  rw [coeff_derivative,← Nat.cast_succ]
  apply Bounded.mul hv (hf _)
  intro k
  rw [← C_eq_natCast,coeff_C]
  split
  · exact FiniteJet.integral_nat hv _
  simp

omit hv

/-- Integral implicit equation normalized at the origin. -/
structure Normal (v : AbsoluteValue K ℝ) (F : Polynomial K[X]) : Prop where
  integral : Bounded₂ v F
  zero : (F.coeff 0).coeff 0 = 0
  unitY : (F.coeff 1).coeff 0 = 1

/-- An integral polynomial graph on which F vanishes past order n. -/
structure Stage (v : AbsoluteValue K ℝ) (F : Polynomial K[X]) (Y : K[X]) (n : ℕ) : Prop where
  integral : Bounded v Y
  zero : Y.coeff 0 = 0
  residual : X^(n+1) ∣ F.eval Y

include hv

theorem next_stage (hf : Normal v F) (h : Stage v F Y n) :
    Stage v F (Y - F.eval Y) (n+1) := by
  let Z := Y - F.eval Y
  have hz : Z.coeff 0 = 0 := by
    rw [show Z = _ from rfl,coeff_sub,h.zero,centre_eval F h.zero,hf.zero,sub_zero]
  refine ⟨h.integral.sub hv (hf.integral.subst hv h.integral),hz,?_⟩
  obtain ⟨D,hd⟩ := sub_dvd_eval_sub Z Y F.divX
  have hstep : F.eval Z = F.eval Y * (1 - F.divX.eval Z - Y*D) := by
    have he : F.eval Z - F.eval Y =
        (Z-Y)*F.divX.eval Z + Y*(F.divX.eval Z - F.divX.eval Y) := by
      rw [eval_divX F Z,eval_divX F Y]
      ring
    rw [hd,show Z-Y = -(F.eval Y) by unfold Z; ring] at he
    linear_combination he
  have hdiv : X ∣ 1 - F.divX.eval Z - Y*D := by
    rw [X_dvd_iff,coeff_sub,coeff_sub,show (1:K[X]).coeff 0 = 1 by simp,centre_eval _ hz,coeff_divX,
      zero_add,hf.unitY,coeff_zero_eq_eval_zero (Y*D),eval_mul,← coeff_zero_eq_eval_zero Y,h.zero]
    simp
  change X^(n+1+1) ∣ F.eval Z
  rw [hstep,pow_succ]
  exact mul_dvd_mul h.residual hdiv

theorem stages (hf : Normal v F) (n : ℕ) : ∃ Y, Stage v F Y n := by
  induction n with
  | zero =>
    refine ⟨0,bounded_zero _,by simp,?_⟩
    rw [zero_add,pow_one,X_dvd_iff,centre_eval F (by simp),hf.zero]
  | succ n ih =>
    obtain ⟨Y,h⟩ := ih
    exact ⟨_,next_stage hv hf h⟩

end Schinzel.FiniteContact
