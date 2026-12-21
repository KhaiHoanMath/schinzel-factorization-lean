module

public import Schinzel.Grid

@[expose] public section

/-!
# The Fejér kernel and a finite sampling inequality

A positive trigonometric kernel gives a bound for each frequency window
by the largest row sum. The two indices of the kernel are kept separate
so that the frequency multiplicities require no convolution convention.
-/

noncomputable section
namespace Schinzel.Grid
open Finset
open scoped ComplexConjugate

variable {ι : Type*} {s : Finset ι} {z : ι → ℂ} {T J : ℕ}

def sheetSum (s : Finset ι) (z c : ι → ℂ) (j : ℤ) : ℂ :=
  ∑ i ∈ s, c i * z i ^ j

def fejer (T : ℕ) (u v : ℂ) : ℝ := ‖∑ a ∈ range T, (u * conj v) ^ a‖ ^ 2

theorem fejer_comm (T : ℕ) (u v : ℂ) : fejer T u v = fejer T v u := by
  unfold fejer
  rw [← Complex.norm_conj (∑ a ∈ range T, (u * conj v) ^ a), map_sum]
  simp only [map_pow, map_mul, starRingEnd_self_apply, mul_comm (conj u)]

private theorem fejer_geometric {w : ℂ} (hw : ‖w‖ = 1) (T : ℕ) :
    (∑ b ∈ range T, ∑ a ∈ range T, w ^ ((a : ℤ) - b)) =
      ((‖∑ a ∈ range T, w ^ a‖ ^ 2 : ℝ) : ℂ) := by
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have hi : w⁻¹ = conj w := by
    rw [← one_div, div_eq_iff hn, Complex.conj_mul', hw]
    norm_num
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [zpow_sub₀ hn, zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow, hi, map_pow]

private theorem sheetSum_square (s : Finset ι) (z c : ι → ℂ) (j : ℤ) :
    ((‖sheetSum s z c j‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ s ×ˢ s, c p.1 * conj (c p.2) * (z p.1 * conj (z p.2)) ^ j := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', sheetSum, map_sum, sum_mul, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_zpow₀, mul_zpow]
  ring

theorem fejer_identity (hz : ∀ i ∈ s, ‖z i‖ = 1) (c : ι → ℂ) (T : ℕ) :
    ((∑ b ∈ range T, ∑ a ∈ range T, ‖sheetSum s z c ((a : ℤ) - b)‖^2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ k ∈ s, c i * conj (c k) * (fejer T (z i) (z k) : ℂ) := by
  simp only [Complex.ofReal_sum, sheetSum_square]
  rw [← sum_product' s s]
  conv_lhs => enter [2, b]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hi, hk⟩ := mem_product.mp hp
  have hw : ‖z p.1 * conj (z p.2)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, hz _ hi, hz _ hk, one_mul]
  rw [fejer, ← fejer_geometric hw T, mul_sum]
  exact sum_congr rfl fun _ _ => (mul_sum ..).symm

theorem fejer_bound (hz : ∀ i ∈ s, ‖z i‖ = 1) (c : ι → ℂ) {A : ℝ}
    (hA : ∀ i ∈ s, (∑ k ∈ s, fejer T (z i) (z k)) ≤ A) :
    (∑ b ∈ range T, ∑ a ∈ range T, ‖sheetSum s z c ((a : ℤ) - b)‖^2) ≤
      A * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  let g (i k : ι) := ‖c i‖^2 * fejer T (z i) (z k)
  have h := congrArg (fun w : ℂ => ‖w‖) (fejer_identity hz c T)
  have hp : 0 ≤ ∑ b ∈ range T, ∑ a ∈ range T, ‖sheetSum s z c ((a : ℤ) - b)‖^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp] at h
  rw [h]
  calc
    _ ≤ ∑ i ∈ s, ∑ k ∈ s, (g i k + g k i) / 2 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      have hk : 0 ≤ fejer T (z i) (z k) := sq_nonneg _
      unfold g
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hk, fejer_comm T (z k) (z i)]
      nlinarith only [mul_nonneg (sq_nonneg (‖c i‖ - ‖c k‖)) hk]
    _ = ∑ i ∈ s, ∑ k ∈ s, g i k := by
      simp_rw [← sum_div, sum_add_distrib]
      rw [sum_comm (f := fun i k => g k i)]
      ring
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      unfold g
      rw [← mul_sum, mul_comm A]
      exact mul_le_mul_of_nonneg_left (hA _ hi) (sq_nonneg _)

end Schinzel.Grid
