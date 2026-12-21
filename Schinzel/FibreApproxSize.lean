module

public import Schinzel.FibreApproxPatches
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Numerical conditions for the Fourier approximation

Taking the number of integrations to be the ceiling of 6S plus two
suffices. The width requirement is linear in the desired logarithmic
accuracy S.
-/

namespace Schinzel
open Real

theorem fibre_approx_size {η S : ℝ} {P : ℕ}
    (hη : 0 < η) (hS : 12 ≤ S) (hc : 2*fibreFourierConstant ≤ exp S)
    (hp : (P:ℝ) ≤ exp S) (hmargin : 240*S ≤ P*η) :
    ∃ s : ℕ, 0 < P ∧ 1/(P:ℝ) < η ∧ 0 ≤ S ∧ 2+3*exp 1 ≤ exp S ∧
      2*(2*(4*((s+2:ℕ)+1 : ℝ)/η))^(s+2) / (P:ℝ)^s * fibreFourierConstant ≤ exp (-(3*S)) := by
  let s := ⌈6*S⌉₊
  let R := 2*(4*((s+2:ℕ)+1 : ℝ)/η)
  have hS₀ : 0 ≤ S := by linarith
  have hP : 0 < (P:ℝ) := pos_of_mul_pos_left (show 0 < (P:ℝ)*η by linarith) hη.le
  have hs₁ : 6*S ≤ s := Nat.le_ceil _
  have hs₂ : (s:ℝ) < 6*S+1 := Nat.ceil_lt_add_one (by positivity)
  have he : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
  have hbig : 2+3*exp 1 ≤ exp S := by linarith [add_one_le_exp S]
  refine ⟨s,Nat.cast_pos.mp hP,(div_lt_iff₀ hP).mpr (by linarith),hS₀,hbig,?_⟩
  have hR : 0 < R := by unfold R; positivity
  have hR' : 3*R ≤ P := by
    unfold R
    push_cast
    field_simp
    linarith
  have hr : R ≤ exp S := le_trans (by linarith : R ≤ (P:ℝ)) hp
  have hratio : R/P ≤ exp (-1) := by
    rw [exp_neg, ← one_div, div_le_div_iff₀ hP (exp_pos _), one_mul]
    exact (mul_le_mul_of_nonneg_left he hR.le).trans (by linarith)
  have hC : 0 ≤ fibreFourierConstant := tsum_nonneg fun _ => by positivity
  have hcost : 2*fibreFourierConstant * R^2 ≤ exp (3*S) := by
    refine (mul_le_mul hc (pow_le_pow_left₀ hR.le hr 2) (by positivity) (by positivity)).trans_eq ?_
    rw [show 3*S = S+(S+S) by ring, exp_add, exp_add, sq]
  calc
    _ = 2*fibreFourierConstant * R^2 * (R/P)^s := by
        change 2*R^(s+2)/(P:ℝ)^s*fibreFourierConstant = _
        rw [pow_add,div_pow]
        ring
    _ ≤ exp (3*S) * exp (-1)^s :=
        mul_le_mul hcost (pow_le_pow_left₀ (by positivity) hratio _) (by positivity) (by positivity)
    _ ≤ _ := by
        rw [← exp_nat_mul, ← exp_add, exp_le_exp]
        linarith

end Schinzel
