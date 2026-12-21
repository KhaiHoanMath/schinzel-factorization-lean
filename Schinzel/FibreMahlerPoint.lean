module

public import Schinzel.FibreMahler

@[expose] public section

/-!
# A pointwise bound on each vertical fibre

Suppose the sum of the moduli of all coefficients of the plane equation
is at most one. In the strip |Im t| ≤ U each coefficient in x acquires
a factor at most exp(L U). The first and last coefficients in y then
control the absolute logarithms of all the nonzero roots in y.
-/

namespace Schinzel
open Polynomial Real

variable {G : Polynomial (ℂ[X])} {L : ℕ} {x : ℂ} {U : ℝ}

theorem norm_eval_le_exp_mul_sum {P : ℂ[X]} (hp : P.natDegree ≤ L)
    (hu : 0 ≤ U) (hx : ‖x‖ ≤ exp U) :
    ‖P.eval x‖ ≤ exp (L * U) * ∑ j ∈ P.support, ‖P.coeff j‖ := by
  rw [eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  have hjL := (le_natDegree_of_mem_supp _ hj).trans hp
  have hpow : ‖x‖ ^ j ≤ exp (L * U) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hx j).trans ?_
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjL) hu)
  rw [norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

theorem plane_eval_sum_le (hL : ∀ i, (G.coeff i).natDegree ≤ L)
    (hn : (∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, ‖(G.coeff i).coeff j‖) ≤ 1)
    (hu : 0 ≤ U) (hx : ‖x‖ ≤ exp U) :
    let f := G.map (evalRingHom x)
    (∑ i ∈ f.support, ‖f.coeff i‖) ≤ exp (L * U) := by
  let f := G.map (evalRingHom x)
  have hs : (∑ i ∈ f.support, ‖f.coeff i‖) ≤ ∑ i ∈ G.support, ‖f.coeff i‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _) (fun _ _ _ => norm_nonneg _)
  refine hs.trans (le_trans ?_ (mul_le_of_le_one_right (exp_pos _).le hn))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold f
  rw [coeff_map]
  exact norm_eval_le_exp_mul_sum (hL i) hu hx

/-- At x there must be no cancellation of the highest or lowest term
in y. Zero roots may occur, since in Lean log 0 is defined to be zero. -/
theorem sum_abs_log_fibre (hL : ∀ i, (G.coeff i).natDegree ≤ L)
    (hn : (∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, ‖(G.coeff i).coeff j‖) ≤ 1)
    (hu : 0 ≤ U) (hx : ‖x‖ ≤ exp U)
    (hmin : G.trailingCoeff.eval x ≠ 0) (hmax : G.leadingCoeff.eval x ≠ 0) :
    let f := G.map (evalRingHom x)
    (f.roots.map fun z => |log ‖z‖|).sum ≤
      2 * (L * U) - log ‖G.leadingCoeff.eval x‖ - log ‖G.trailingCoeff.eval x‖ := by
  let f := G.map (evalRingHom x)
  have hlo : f.coeff G.natTrailingDegree = G.trailingCoeff.eval x := coeff_map _ _
  have hhi : f.leadingCoeff = G.leadingCoeff.eval x :=
    leadingCoeff_map_of_leadingCoeff_ne_zero (evalRingHom x) hmax
  have hfirst (i : ℕ) (hi : i < G.natTrailingDegree) : f.coeff i = 0 := by
    unfold f
    rw [coeff_map, coeff_eq_zero_of_lt_natTrailingDegree hi, map_zero]
  have hf : f ≠ 0 := leadingCoeff_ne_zero.mp (hhi.trans_ne hmax)
  have hm : f.mahlerMeasure ≤ exp (L * U) :=
    (mahlerMeasure_le_sum_norm_coeff f).trans (plane_eval_sum_le hL hn hu hx)
  have hl := (log_le_iff_le_exp (mahlerMeasure_pos_of_ne_zero hf)).mpr hm
  dsimp only
  rw [sum_abs_log_roots_of_first (hlo.trans_ne hmin) hfirst, hlo, hhi,
    logMahlerMeasure_eq_log_MahlerMeasure]
  linarith only [hl]

end Schinzel
