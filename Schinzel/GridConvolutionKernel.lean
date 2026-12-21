module

public import Schinzel.GridConvolutionTaper

@[expose] public section

/-!
# Uniform bound for the tapered multiplier

The kernel is the product of two Dirichlet kernels. Parseval bounds
its sum norm by applying the arithmetic-geometric mean inequality at
each point. This gives a grid-independent bound after normalization.
-/

noncomputable section
namespace Schinzel.Grid
open Finset
open scoped ComplexConjugate

variable {B : ℕ} [NeZero B] {M : ℝ}

theorem amplitude_transform (p : ZMod B → ℂ) (l : ZMod B) :
    amplitude (transform univ p) l = p l := by
  have he (j : ZMod B) :
      (∑ k, (p j * ZMod.stdAddChar (k * j)) * ZMod.stdAddChar (-l * k)) =
        p j * (if j = l then (B : ℂ) else 0) := by
    rw [← orthogonality, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [neg_mul, AddChar.map_neg_eq_conj, mul_comm l k, mul_assoc]
  simp only [amplitude, transform, sum_mul]
  rw [sum_comm]
  simp_rw [he]
  simp [NeZero.ne B]

def taperKernel (P : ℕ) (k : ZMod B) : ℂ :=
  coeff (freqBand B (2 * P)) k * conj (coeff (freqBand B P) k)

private theorem coeff_shift (E : Finset (ZMod B)) (j k : ZMod B) :
    (∑ l : ZMod B, if l + j ∈ E then ZMod.stdAddChar (k * l) else 0) =
      coeff E k * conj (ZMod.stdAddChar (k * j)) := by
  have hh : (∑ l : ZMod B, if l + j ∈ E then ZMod.stdAddChar (k * l) else 0) =
      ∑ r : ZMod B, if r ∈ E then ZMod.stdAddChar (k * r) *
        conj (ZMod.stdAddChar (k * j)) else 0 := by
    apply Fintype.sum_equiv (Equiv.addRight j)
    intro l
    rw [show Equiv.addRight j l = l + j from rfl, ← AddChar.map_neg_eq_conj,
      ← AddChar.map_add_eq_mul,
      show k * (l + j) + -(k * j) = k * l by ring]
  rw [hh, ← sum_filter, coeff, sum_mul]
  simp

/-- The Fourier coefficients count the translates meeting both intervals. -/
theorem taperKernel_eq (P : ℕ) (k : ZMod B) :
    taperKernel P k = ∑ l : ZMod B,
      (((freqBand B P).filter fun j => l + j ∈ freqBand B (2 * P)).card : ℂ) *
        ZMod.stdAddChar (k * l) := by
  rw [taperKernel]
  change coeff _ k * conj (∑ j ∈ freqBand B P, ZMod.stdAddChar (k * j)) = _
  rw [map_sum, mul_sum]
  simp_rw [← coeff_shift]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- Fourier multiplication becomes convolution with the normalized kernel. -/
theorem transform_taper_kernel (P : ℕ) (p : ZMod B → ℂ) (k : ZMod B) :
    (∑ m, transform univ p m * taperKernel P (k - m)) =
      (B : ℂ) * (freqBand B P).card * transform univ (taper P p) k := by
  have hb : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hd : ((freqBand B P).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_freqBand_pos B P).ne'
  simp_rw [taperKernel_eq, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [transform, mul_sum]
  apply sum_congr rfl
  intro l _
  let n : ℂ := ((freqBand B P).filter fun j => l + j ∈ freqBand B (2 * P)).card
  calc
    _ = transform univ (transform univ p) (-l) * n * ZMod.stdAddChar (k * l) := by
      conv_rhs => rw [transform, sum_mul, sum_mul]
      apply sum_congr rfl
      intro m _
      rw [show (k - m) * l = -l * m + k * l by ring, AddChar.map_add_eq_mul]
      dsimp only [n]
      ring
    _ = _ := by
      have he := amplitude_transform p l
      rw [amplitude, div_eq_iff hb] at he
      rw [he, taper, plateau, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
      dsimp only [n]
      field_simp

private theorem coeff_square_sum (I : Finset (ZMod B)) (k : ZMod B) :
    (∑ m, ‖coeff I (k - m)‖ ^ 2) = B * (I.card : ℝ) := by
  have h : (∑ l, ‖coeff I l‖ ^ 2) = B * (I.card : ℝ) := by
    simpa [transform, coeff] using parseval I (fun _ => 1)
  rw [← h]
  exact Fintype.sum_equiv (Equiv.subLeft k) _ _ (fun _ => rfl)

theorem taperKernel_sum_le (P : ℕ) (k : ZMod B) :
    (∑ m, ‖taperKernel P (k - m)‖) ≤ 2 * (B : ℝ) * (freqBand B P).card := by
  have h (m : ZMod B) (_ : m ∈ univ) :
      2 * ‖taperKernel P (k-m)‖ ≤ ‖coeff (freqBand B (2*P)) (k-m)‖ ^ 2 +
        ‖coeff (freqBand B P) (k-m)‖ ^ 2 := by
    rw [taperKernel, norm_mul, Complex.norm_conj]
    linarith only [sq_nonneg (‖coeff (freqBand B (2*P)) (k-m)‖ - ‖coeff (freqBand B P) (k-m)‖)]
  have hs := sum_le_sum h
  rw [← mul_sum, sum_add_distrib, coeff_square_sum, coeff_square_sum] at hs
  have hc : ((freqBand B (2*P)).card : ℝ) ≤ 2 * (freqBand B P).card := by
    exact_mod_cast card_freqBand_double B P
  linarith only [hs, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg B),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (Nat.cast_nonneg (freqBand B P).card)]

theorem transform_taper_bound (P : ℕ) {p : ZMod B → ℂ}
    (h : ∀ k, ‖transform univ p k‖ ≤ M) (k : ZMod B) :
    ‖transform univ (taper P p) k‖ ≤ 2 * M := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne B))
  have hd : 0 < ((freqBand B P).card : ℝ) := Nat.cast_pos.mpr (card_freqBand_pos B P)
  have hm := (norm_nonneg _).trans (h 0)
  apply le_of_mul_le_mul_left _ (mul_pos hb hd)
  have he := congrArg norm (transform_taper_kernel P p k)
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at he
  rw [← he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ m, M * ‖taperKernel P (k - m)‖ := by
      apply sum_le_sum
      intro m _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h m) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (taperKernel_sum_le P k) hm).trans_eq (by ring)

end Schinzel.Grid
