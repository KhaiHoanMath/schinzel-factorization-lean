module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.ZPow

@[expose] public section

/-!
# Growth of a Laurent polynomial away from the unit circle

Use the same indexing of exponents as in the sheet matrix. Multiplication
by a power clears the negative exponents, once in each direction. The
maximum modulus principle then incurs no loss depending on the number
of coefficients.
-/

namespace Schinzel
open Metric Set

variable {P : ℕ} {p : Fin (2*P+1) → ℂ} {C : ℝ}

noncomputable def fibreLaurent (p : Fin (2*P+1) → ℂ) (z : ℂ) : ℂ :=
  ∑ k, p k * z ^ ((k.val : ℤ) - P)

theorem fibre_laurent_differentiable (p : Fin (2*P+1) → ℂ) :
    Differentiable ℂ (fun t : ℂ => fibreLaurent p (Complex.exp (t*Complex.I))) := by
  unfold fibreLaurent
  refine Differentiable.fun_sum fun k _ => Differentiable.mul (by fun_prop) ?_
  exact Differentiable.zpow (by fun_prop) (.inl fun _ => Complex.exp_ne_zero _)

private theorem fibre_shift_disc {f Q : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ C)
    (hd : Differentiable ℂ Q) (he : ∀ z ≠ 0, Q z = f z * z^P)
    {z : ℂ} (hz : z ≠ 0) (hn : ‖z‖ ≤ 1) : ‖f z‖ * ‖z‖^P ≤ C := by
  rw [← norm_pow, ← norm_mul, ← he z hz]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := closedBall 0 1) isBounded_closedBall hd.diffContOnCl ?_
    (subset_closure (mem_closedBall_zero_iff.mpr hn))
  intro w hw
  have h : ‖w‖ = 1 := by simpa [frontier_closedBall (0 : ℂ) one_ne_zero] using hw
  have hw₀ := norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero : ‖w‖ ≠ 0)
  rw [he w hw₀, norm_mul, norm_pow, h, one_pow, mul_one]
  exact hf w h

private theorem fibre_laurent_inside
    (hp : ∀ z : ℂ, ‖z‖ = 1 → ‖fibreLaurent p z‖ ≤ C)
    {z : ℂ} (hz : z ≠ 0) (hn : ‖z‖ ≤ 1) : ‖fibreLaurent p z‖ * ‖z‖^P ≤ C := by
  refine fibre_shift_disc (Q := fun x => ∑ k, p k * x ^ k.val) hp
    (by fun_prop) ?_ hz hn
  intro w hw
  unfold fibreLaurent
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← zpow_natCast w P, ← zpow_add₀ hw, sub_add_cancel, zpow_natCast]

private theorem fibre_laurent_outside
    (hp : ∀ z : ℂ, ‖z‖ = 1 → ‖fibreLaurent p z‖ ≤ C)
    {z : ℂ} (hz : z ≠ 0) (hn : ‖z‖ ≤ 1) : ‖fibreLaurent p z⁻¹‖ * ‖z‖^P ≤ C := by
  refine fibre_shift_disc (f := fun x => fibreLaurent p x⁻¹)
    (Q := fun x => ∑ k, p k * x ^ (2*P - k.val))
    (fun w hw => hp _ (by rw [norm_inv, hw, inv_one]))
    (by fun_prop) ?_ hz hn
  intro w hw
  unfold fibreLaurent
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : -((k.val : ℤ) - P) + P = ((2*P - k.val : ℕ) : ℤ) := by omega
  rw [mul_assoc, inv_zpow, ← zpow_neg, ← zpow_natCast w P, ← zpow_add₀ hw, h, zpow_natCast]

/-- The exponential growth estimate on both sides of the real axis. -/
theorem fibre_laurent_growth (hp : ∀ z : ℂ, ‖z‖ = 1 → ‖fibreLaurent p z‖ ≤ C) (t : ℂ) :
    ‖fibreLaurent p (Complex.exp (t*Complex.I))‖ ≤ C * Real.exp (P*|t.im|) := by
  let z := Complex.exp (t*Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have h : ‖z‖ = Real.exp (-t.im) := by simp [z, Complex.norm_exp]
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, ← mul_neg,
    Real.exp_nat_mul]
  rcases le_total 0 t.im with hs | hs
  · rw [abs_of_nonneg hs, ← h]
    exact fibre_laurent_inside hp hz (by rw [h]; exact Real.exp_le_one_iff.mpr (by linarith))
  · have hi : ‖z⁻¹‖ = Real.exp t.im := by rw [norm_inv, h, Real.exp_neg, inv_inv]
    have he := fibre_laurent_outside hp (inv_ne_zero hz)
      (by rw [hi]; exact Real.exp_le_one_iff.mpr hs)
    rw [inv_inv, hi] at he
    rw [abs_of_nonpos hs, neg_neg]
    exact he

end Schinzel
