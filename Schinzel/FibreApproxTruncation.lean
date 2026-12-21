module

public import Schinzel.FibreApproxLaurent
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# Uniform Fourier truncation on the circle

Reserve two integrations by parts for a fixed summable majorant.
Compared to estimating a tail integral directly, this costs one
extra derivative and removes all variable constants from the sum.
-/

namespace Schinzel
open Real Finset

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {P s : ℕ} {B : ℝ} {f : C(AddCircle (2*π), ℂ)}

/-- The absolute constant used for both tails together. -/
noncomputable def fibreFourierConstant : ℝ := ∑' n : ℤ, (1:ℝ)/(n:ℝ)^2

private theorem fibre_fourier_exp (n : ℤ) (u : ℝ) :
    fourier n (u : AddCircle (2*π)) = Complex.exp (u*Complex.I) ^ n := by
  rw [fourier_coe_apply, ← Complex.exp_int_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  field_simp

/-- The Laurent polynomial represented in the column order used for the
evaluation matrices. -/
noncomputable def fibreTruncation (f : C(AddCircle (2*π), ℂ)) (P : ℕ) (k : Fin (2*P+1)) :
    ℂ := fourierCoeff f ((k.val : ℤ) - P)

theorem fibre_truncation_eval (f : C(AddCircle (2*π), ℂ)) (P : ℕ) (u : ℝ) :
    fibreLaurent (fibreTruncation f P) (Complex.exp (u*Complex.I)) =
      ∑ n ∈ Icc (-(P:ℤ)) P, fourierCoeff f n • fourier n (u : AddCircle (2*π)) := by
  unfold fibreLaurent
  refine sum_bij (fun k _ => (k.val : ℤ) - P) ?_ ?_ ?_ ?_
  · intro k _
    rw [mem_Icc]; omega
  · intro i _ j _ he
    exact Fin.ext (by omega)
  · intro n hn
    rw [mem_Icc] at hn
    exact ⟨⟨(n+P).toNat, by omega⟩, mem_univ _, by dsimp; omega⟩
  · intro k _
    rw [smul_eq_mul, fibre_fourier_exp]
    rfl

private theorem fibre_tail_point (hp : 0 < P)
    (hd : ∀ n : ℤ, n ≠ 0 → |(n:ℝ)|^(s+2)*‖fourierCoeff f n‖ ≤ B)
    (n : ℤ) (hn : n ∉ Icc (-(P:ℤ)) P) :
    ‖fourierCoeff f n‖ ≤ B / (P:ℝ)^s * (1 / (n:ℝ)^2) := by
  have hn' : (P:ℤ) < |n| := by
    rw [mem_Icc] at hn
    rw [lt_abs]; omega
  have hn₀ : n ≠ 0 := by intro h; simp [h] at hn'; omega
  have he : (P:ℝ) < |(n:ℝ)| := by exact_mod_cast hn'
  have hi : (n:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₀
  rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity), ← sq_abs (n:ℝ), mul_comm]
  have hh := hd n hn₀
  rw [pow_add] at hh
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) he.le _) (sq_nonneg _)) (norm_nonneg _)).trans hh

/-- An absolute error estimate, uniform in the angular variable. -/
theorem fibre_truncation_error (hp : 0 < P) (hB : 0 ≤ B)
    (hd : ∀ n : ℤ, n ≠ 0 → |(n:ℝ)|^(s+2)*‖fourierCoeff f n‖ ≤ B) (u : ℝ) :
    ‖f (u : AddCircle (2*π)) - fibreLaurent (fibreTruncation f P)
      (Complex.exp (u*Complex.I))‖ ≤ B / (P:ℝ)^s * fibreFourierConstant := by
  let S := Icc (-(P:ℤ)) P
  let g (n : ℤ) := B / (P:ℝ)^s * (1 / (n:ℝ)^2)
  have hsum : HasSum g (B / (P:ℝ)^s * fibreFourierConstant) :=
    (Real.summable_one_div_int_pow.mpr (show 1 < (2:ℕ) by decide)).hasSum.mul_left _
  have hs : Summable (fourierCoeff f) := by
    apply Summable.of_norm_bounded_eventually hsum.summable
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with n hn
    exact fibre_tail_point hp hd n hn
  let T (n : ℤ) := fourierCoeff f n • fourier n (u : AddCircle (2*π))
  let H (n : ℤ) := if n ∈ S then T n else 0
  have hh : HasSum H (∑ n ∈ S, T n) := by
    have h : HasSum H (∑ n ∈ S, H n) :=
      hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
    rwa [sum_congr rfl (show ∀ i ∈ S, H i = T i from fun _ hi => ite_eq_left hi)] at h
  rw [fibre_truncation_eval]
  refine ((has_pointwise_sum_fourier_series_of_summable hs (u : AddCircle (2*π))).sub hh
    ).norm_le_of_bounded hsum fun i => ?_
  change ‖T i - H i‖ ≤ g i
  by_cases hi : i ∈ S
  · simp only [H, ite_eq_left hi, sub_self, norm_zero, g]
    positivity
  · rw [show H i = 0 from ite_eq_right hi, sub_zero]
    unfold T
    rw [norm_smul, fourier_apply, Circle.norm_coe, mul_one]
    exact fibre_tail_point hp hd i hi

end Schinzel
