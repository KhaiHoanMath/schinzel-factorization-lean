module

public import Schinzel.ArchGraph
public import Schinzel.ArchInterpolation

@[expose] public section

/-!
# Exponential sums in two variables

For a monomial indexed by i, the two frequencies are the exponents
in the direction of the line and the transverse direction respectively.
The constants below depend only on those frequencies and the sum
of the absolute values of the coefficients.
-/

namespace Schinzel.Arch
open Finset

variable {ι : Type*} {s : Finset ι} {a b c : ι → ℂ} {C M : ℝ}

noncomputable def bidiscSum (s : Finset ι) (a b c : ι → ℂ) (z w : ℂ) : ℂ :=
  ∑ i ∈ s, c i * Complex.exp (a i*z + b i*w)

theorem bidiscSum_slice (s : Finset ι) (a b c : ι → ℂ) :
    (fun z => bidiscSum s a b c z 0) = exponentialSum s a c := by
  funext z
  simp [bidiscSum,exponentialSum]

@[simp] theorem bidiscSum_zero (s : Finset ι) (a b c : ι → ℂ) :
    bidiscSum s a b c 0 0 = ∑ i ∈ s, c i := by simp [bidiscSum]

theorem bidiscSum_curve (s : Finset ι) (a b c : ι → ℂ) (φ : ℂ → ℂ)
    (z : ℂ) (hd : DifferentiableAt ℂ φ z) :
    HasDerivAt (fun x => bidiscSum s a b c x (φ x))
      (bidiscSum s a b (c*a) z (φ z) + bidiscSum s a b (c*b) z (φ z)*deriv φ z) z := by
  simp only [bidiscSum,Pi.mul_apply,sum_mul,← sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_id' z).const_mul (a i)).add
    (hd.hasDerivAt.const_mul (b i))).cexp.const_mul (c i) using 1
  simp only [Pi.add_apply]
  ring

theorem bidiscSum_horizontal (s : Finset ι) (a b c : ι → ℂ) (w z : ℂ) :
    HasDerivAt (fun x => bidiscSum s a b c x w) (bidiscSum s a b (c*a) z w) z := by
  simpa using bidiscSum_curve s a b c (fun _ => w) z (differentiableAt_const _)

theorem bidiscSum_vertical (s : Finset ι) (a b c : ι → ℂ) (z w : ℂ) :
    HasDerivAt (bidiscSum s a b c z) (bidiscSum s a b (c*b) z w) w := by
  simp only [bidiscSum,Pi.mul_apply]
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_id' w).const_mul (b i)).const_add (a i*z)).cexp.const_mul (c i) using 1
  ring

theorem bidiscSum_bound (hC : 0 ≤ C) (ha : ∀ i ∈ s, ‖a i‖ ≤ C)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ C) {d : ι → ℂ}
    (hd : ∀ i ∈ s, ‖d i‖ ≤ ‖c i‖ * (1+C)^2)
    {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖bidiscSum s a b d z w‖ ≤ (∑ i ∈ s, ‖c i‖) * (1+C)^2 * Real.exp (2*C) := by
  rw [bidiscSum,sum_mul,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i hi => ?_))
  rw [norm_mul,Complex.norm_exp]
  refine mul_le_mul (hd i hi) (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
  refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul,norm_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans (ha i hi))
    ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (hb i hi))

theorem bidiscSum_data (hC : 0 ≤ C) (ha : ∀ i ∈ s, ‖a i‖ ≤ C)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ C) (hm : 0 < M)
    (hM : (∑ i ∈ s, ‖c i‖) * (1+C)^2 * Real.exp (2*C) ≤ M) :
    BidiscData (bidiscSum s a b c) (bidiscSum s a b (c*a)) (bidiscSum s a b (c*b)) M := by
  have h1 {d : ι → ℂ} (hd : ∀ i ∈ s, ‖d i‖ ≤ C)
      (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖bidiscSum s a b (c*d) z w‖ ≤ M := by
    refine (bidiscSum_bound hC ha hb (fun i hi => ?_) hz hw).trans hM
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left ((hd i hi).trans (by nlinarith)) (norm_nonneg _)
  have h2 {d : ι → ℂ} (hd : ∀ i ∈ s, ‖d i‖ ≤ C)
      (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖bidiscSum s a b (c*b*d) z w‖ ≤ M := by
    refine (bidiscSum_bound hC ha hb (fun i hi => ?_) hz hw).trans hM
    rw [Pi.mul_apply,Pi.mul_apply,norm_mul,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (hb i hi) (hd i hi) (norm_nonneg _) hC).trans (by nlinarith)) (norm_nonneg _)
  refine ⟨hm,bidiscSum_curve s a b c,bidiscSum_vertical s a b c,h1 ha,h1 hb,?_⟩
  intro z w hz hw
  have h0 : ‖(0:ℂ)‖ ≤ 1 := by simp
  have hx := disc_mean_value (bidiscSum_horizontal s a b (c*b) w)
    (fun x hx => h2 ha x w hx hw) hz h0
  have hy := disc_mean_value (bidiscSum_vertical s a b (c*b) 0)
    (fun y hy => h2 hb 0 y h0 hy) hw h0
  rw [sub_zero] at hx hy
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hx hy)

end Schinzel.Arch
