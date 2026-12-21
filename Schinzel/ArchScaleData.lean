module

public import Schinzel.ArchMarkedGroup

@[expose] public section

/-!
# Numerical scales for lifting

The coarse radius gives a short interval of logarithms. At the fine
radius the change of variable ζ = −(z/N + d w) is absorbed by the
margin built into the choice of scale.
-/

namespace Schinzel.Arch
open Real

variable {A H D L N : ℝ} {t : ℕ} {z w d b : ℂ}

theorem coarse_scales (hA : 1 ≤ A) (ht : 0 < t) (hD : 0 ≤ D)
    (hL : 400*t*A+D ≤ L) (hz : ‖z‖ ≤ exp (-L)) (hw : ‖w‖ ≤ exp (20*A) * ‖z‖) :
    ‖z‖ ≤ 1 ∧ ‖w‖ ≤ exp (-D) := by
  have h : A ≤ t*A := le_mul_of_one_le_left (by linarith) (by exact_mod_cast ht)
  refine ⟨hz.trans (exp_le_one_iff.mpr (by linarith)),hw.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hz (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

theorem fine_transverse (hA : 1 ≤ A) (ht : 0 < t) (hH : 1 ≤ H)
    (hL : 400*t*A+10*H ≤ L) (hz : ‖z‖ ≤ exp (-L))
    (hw : ‖w‖ ≤ exp (20*A) * ‖z‖) (hb : ‖b‖ ≤ exp H) :
    ‖b*w‖ ≤ exp (-(10*A+6*H)) := by
  have h : A ≤ t*A := le_mul_of_one_le_left (by linarith) (by exact_mod_cast ht)
  rw [norm_mul]
  refine (mul_le_mul hb (hw.trans (mul_le_mul_of_nonneg_left hz (exp_pos _).le))
    (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith

theorem fine_shift (hA : 1 ≤ A) (ht : 0 < t) (hH : 1 ≤ H) (hN : 1 ≤ N)
    (hL : 400*t*A+10*H ≤ L)
    (hw : ‖w‖ ≤ exp (20*A) * ‖z‖) (hd : ‖d‖ ≤ exp H) :
    ‖-(z/N + d*w)‖ ≤ exp (L-(2*H)) * ‖z‖ := by
  have h : A ≤ t*A := le_mul_of_one_le_left (by linarith) (by exact_mod_cast ht)
  have hn : 1 ≤ ‖(N:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    exact hN
  have he : 1 ≤ exp H * exp (20*A) := by rw [← exp_add,one_le_exp_iff]; linarith
  have he' : 2 * (exp H * exp (20*A)) ≤ exp (L-(2*H)) := by
    refine (mul_le_mul_of_nonneg_right
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) (by positivity)).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  rw [norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_mul]
  have hz' := div_le_self (norm_nonneg z) hn
  have hw' := mul_le_mul hd hw (norm_nonneg _) (exp_pos _).le
  linarith only [hz',hw',mul_le_mul_of_nonneg_right he (norm_nonneg z),
    mul_le_mul_of_nonneg_right he' (norm_nonneg z)]
theorem fine_weight {ζ : ℂ} (hζ : ζ ≠ 0) (hz : ‖z‖ ≤ exp (-L))
    (he : ‖ζ‖ ≤ exp (L-(2*H)) * ‖z‖) :
    ‖ζ‖ ≤ exp (-(2*H)) ∧ log (exp (-L)/‖z‖) ≤ log (exp (-(2*H))/‖ζ‖) := by
  have hz' : 0 < ‖z‖ := pos_of_mul_pos_right ((norm_pos_iff.mpr hζ).trans_le he)
    (exp_pos _).le
  have h : exp (L-(2*H))*exp (-L) = exp (-(2*H)) := by
    rw [← exp_add]; congr 1; ring
  refine ⟨he.trans ((mul_le_mul_of_nonneg_left hz (exp_pos _).le).trans h.le),
    log_le_log (by positivity) ((div_le_div_iff₀ hz' (norm_pos_iff.mpr hζ)).mpr ?_)⟩
  rw [← h]
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos (-L)).le]

theorem fine_error (hA : 1 ≤ A) (hH : 1 ≤ H) {ξ : ℂ}
    (hξ : ‖ξ‖ ≤ exp (-(10*A+6*H))) {B Y : ℝ} (hB : B ≤ exp A)
    (hY : exp (-A)/2 ≤ Y * exp H) :
    exp H * ‖ξ‖ ≤ 1 ∧ ‖ξ‖ ≤ 1/4 ∧ B * exp H ^ 2 * ‖ξ‖ ≤ Y/4 := by
  refine ⟨(mul_le_mul_of_nonneg_left hξ (exp_pos _).le).trans ?_,hξ.trans ?_,?_⟩
  · rw [← exp_add,exp_le_one_iff]
    linarith
  · rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (10*A+6*H)])
  · apply le_of_mul_le_mul_right _ (exp_pos H)
    calc
      _ ≤ exp A * exp H ^ 2 * exp (-(10*A+6*H)) * exp H :=
        mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_right hB (by positivity)) hξ
          (norm_nonneg _) (by positivity)) (exp_pos _).le
      _ ≤ exp (-A)/8 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
        refine (mul_le_mul_of_nonneg_left
          (show 8 ≤ exp 7 by linarith [add_one_le_exp 7]) (by positivity)).trans ?_
        rw [sq,← exp_add,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
        linarith
      _ ≤ _ := by linarith only [hY]

end Schinzel.Arch
