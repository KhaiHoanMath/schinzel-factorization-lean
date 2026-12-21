module

public import Schinzel.ArchMoments
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# Exponential sums on a complex disc

The Taylor series gives a majorant in terms of the largest of the
initial moments. This avoids a bound for the inverse Vandermonde
matrix, which could diverge with the specialization direction.
-/

namespace Schinzel.Arch
open Finset

variable {ι : Type*} {s : Finset ι} {a c : ι → ℂ} {C B : ℝ}

noncomputable def exponentialSum (s : Finset ι) (a c : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, c i * Complex.exp (a i*z)

@[simp] theorem exponentialSum_zero (s : Finset ι) (a c : ι → ℂ) :
    exponentialSum s a c 0 = ∑ i ∈ s, c i := by simp [exponentialSum]

theorem exponentialSum_deriv (s : Finset ι) (a c : ι → ℂ) (z : ℂ) :
    HasDerivAt (exponentialSum s a c) (exponentialSum s a (fun i => c i*a i) z) z := by
  unfold exponentialSum
  apply HasDerivAt.fun_sum
  intro i _
  convert ((hasDerivAt_id' z).const_mul (a i)).cexp.const_mul (c i) using 1
  ring

theorem exponentialSum_differentiable (s : Finset ι) (a c : ι → ℂ) :
    Differentiable ℂ (exponentialSum s a c) :=
  fun z => (exponentialSum_deriv s a c z).differentiableAt

theorem exponentialSum_iteratedDeriv (s : Finset ι) (a c : ι → ℂ) (k : ℕ) :
    iteratedDeriv k (exponentialSum s a c) =
      exponentialSum s a (fun i => c i * a i ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [(exponentialSum_deriv _ _ _ _).deriv]
    simp only [pow_succ, mul_assoc]

@[simp] theorem exponentialSum_moment (s : Finset ι) (a c : ι → ℂ) (k : ℕ) :
    iteratedDeriv k (exponentialSum s a c) 0 = moment s a c k := by
  rw [exponentialSum_iteratedDeriv, exponentialSum_zero]
  rfl

theorem exponentialSum_hasSum (s : Finset ι) (a c : ι → ℂ) (z : ℂ) :
    HasSum (fun k : ℕ => moment s a c k * z^k / (k.factorial : ℂ))
      (exponentialSum s a c z) := by
  have h : HasSum (fun k : ℕ => ∑ i ∈ s, c i * ((a i*z)^k / (k.factorial:ℂ)))
      (exponentialSum s a c z) := by
    unfold exponentialSum
    rw [Complex.exp_eq_exp_ℂ]
    exact hasSum_sum (a := fun i => c i * NormedSpace.exp (a i*z)) (s := s)
      (f := fun i (k : ℕ) => c i * ((a i*z)^k / (k.factorial:ℂ)))
      fun i _ => (NormedSpace.expSeries_div_hasSum_exp (a i*z)).mul_left (c i)
  convert h using 1
  funext k
  rw [moment, sum_mul, sum_div]
  exact sum_congr rfl fun i _ => by rw [mul_pow]; ring

theorem exponentialSum_bound (hC : 0 ≤ C) (ha : ∀ i ∈ s, ‖a i‖ ≤ C)
    (hB : 0 ≤ B) (hb : ∀ k < s.card, ‖moment s a c k‖ ≤ B) (z : ℂ) :
    ‖exponentialSum s a c z‖ ≤ B * Real.exp ((2*C+2)*‖z‖) := by
  rw [Real.exp_eq_exp_ℝ]
  apply (exponentialSum_hasSum s a c z).norm_le_of_bounded
    ((NormedSpace.expSeries_div_hasSum_exp ((2*C+2)*‖z‖)).mul_left B)
  intro k
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, mul_pow, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  convert mul_le_mul_of_nonneg_right (moment_bound hC ha hB hb k)
    (show 0 ≤ ‖z‖ ^ k by positivity) using 1
  ring

end Schinzel.Arch
