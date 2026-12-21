module

public import Schinzel.Grid
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# The logarithmic kernel in Section 4

A complex point outside the closed unit disc is reflected across the unit
circle. Its phase is unchanged. A second, uniform contraction by r allows
the logarithmic series to be summed without a singularity on the diagonal.
-/

open Finset
open scoped ComplexConjugate

noncomputable section

namespace Schinzel.Grid

/-- The factor lost at points outside the disc. -/
def scale (z : ℂ) : ℝ := max 1 ‖z‖

theorem scale_pos (z : ℂ) : 0 < scale z :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- The complex number of modulus exp(-|log |z||) and argument arg z
for z ≠ 0, extended to zero. -/
def fold (z : ℂ) : ℂ := z / (scale z : ℂ)^2

theorem fold_le_one (z : ℂ) : ‖fold z‖ ≤ 1 := by
  have hz := scale_pos z
  rw [fold, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz,
    div_le_iff₀ (by positivity), one_mul, sq]
  exact (le_max_right _ _).trans (le_mul_of_one_le_right hz.le (le_max_left _ _))

private theorem chord_aux {t : ℝ} {z w : ℂ}
    (hz : ‖z‖ ≤ t) (hw : ‖w‖ ≤ t) :
    ‖z - w‖ * t ≤ ‖(t : ℂ)^2 - z * conj w‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Complex.sq_norm (z-w), Complex.sq_norm ((t : ℂ)^2 - z * conj w),
    Complex.normSq_sub, Complex.normSq_sub, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Complex.conj_re, Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  linarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg z) hz 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg w) hw 2))]

theorem chord_le (z w : ℂ) :
    ‖z-w‖ ≤ scale z * scale w * ‖1 - fold z * conj (fold w)‖ := by
  have hz := scale_pos z
  have hw := scale_pos w
  let t := scale z * scale w
  have ht : 0 < t := mul_pos hz hw
  have hz' : ‖z‖ ≤ t :=
    (le_max_right _ _).trans (le_mul_of_one_le_right hz.le (le_max_left _ _))
  have hw' : ‖w‖ ≤ t :=
    (le_max_right _ _).trans (le_mul_of_one_le_left hw.le (le_max_left _ _))
  have he : (t : ℂ)^2 - z * conj w =
      (t : ℂ)^2 * (1 - fold z * conj (fold w)) := by
    simp only [t, fold, Complex.ofReal_mul, map_div₀, map_pow, Complex.conj_ofReal]
    have hz' : (scale z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    have hw' : (scale w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
    field_simp
  apply le_of_mul_le_mul_right _ ht
  refine (chord_aux hz' hw').trans (le_of_eq ?_)
  rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  unfold t
  ring

theorem contract_le {r : ℝ} (hr : 0 < r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    r * ‖1-z‖ ≤ ‖1 - (r : ℂ)^2 * z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Complex.sq_norm (1-z), Complex.sq_norm (1 - (r : ℂ)^2 * z),
    Complex.normSq_sub, Complex.normSq_sub, one_mul, one_mul, Complex.conj_re,
    Complex.conj_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_one, Complex.normSq_eq_norm_sq]
  have hr₂ : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr'.le
  have hz₂ : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  linarith only [mul_nonneg (sub_nonneg.mpr hr₂)
    (sub_nonneg.mpr ((mul_le_of_le_one_right (sq_nonneg _) hz₂).trans hr₂))]

variable {α : Type*} (s : Finset α) (u : α → ℂ) {r : ℝ}

private theorem weighted_lt (hr : 0 < r) (hr' : r < 1) {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖(r : ℂ)^2 * (z * conj w)‖ < 1 := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    norm_mul, Complex.norm_conj]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _)
    ((mul_le_of_le_one_right (norm_nonneg _) hw).trans hz)) (pow_lt_one₀ hr.le hr' (by decide))

/-- The logarithmic energy identity on an arbitrary finite sheet. The term
at n = 0 is zero by the convention for division in Lean. -/
theorem log_energy (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) (hr : 0 < r) (hr' : r < 1) :
    HasSum (fun n : ℕ ↦ r^(2*n) * ‖∑ i ∈ s, u i ^ n‖^2 / n)
      (∑ i ∈ s, ∑ j ∈ s, -Real.log ‖1 - (r : ℂ)^2 * (u i * conj (u j))‖) := by
  have h : HasSum
      (fun n : ℕ ↦ ∑ i ∈ s, ∑ j ∈ s, ((r : ℂ)^2 * (u i * conj (u j))) ^ n / n)
      (∑ i ∈ s, ∑ j ∈ s, -Complex.log (1 - (r : ℂ)^2 * (u i * conj (u j)))) :=
    hasSum_sum fun i hi ↦ hasSum_sum fun j hj ↦
      Complex.hasSum_taylorSeries_neg_log (weighted_lt hr hr' (hu i hi) (hu j hj))
  have h' := Complex.hasSum_re h
  simp only [Complex.re_sum, Complex.neg_re, Complex.log_re] at h'
  apply h'.congr_fun
  intro n
  have he : ((r^(2*n) * ‖∑ i ∈ s, u i ^ n‖^2 / (n : ℝ) : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, ((r : ℂ)^2 * (u i * conj (u j))) ^ n / n := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
      ← Complex.mul_conj', map_sum, sum_mul, pow_mul, Complex.ofReal_natCast]
    simp_rw [mul_sum, sum_div, mul_pow, map_pow]
  simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re he

/-- On the diagonal, logarithmic growth comes from the contraction. -/
theorem diagonal_le (hr : 0 < r) (hr' : r < 1) (z : ℂ) :
    -Real.log ‖1 - (r : ℂ)^2 * (fold z * conj (fold z))‖ ≤ -Real.log (1 - r^2) := by
  apply neg_le_neg
  apply Real.log_le_log (sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide)))
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    norm_mul, Complex.norm_conj, ← sq]
  exact sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (fold_le_one z))) _

/-- For distinct points the error is controlled by the two exterior
radii and a single factor of the contraction. -/
theorem off_diagonal_le (hr : 0 < r) (hr' : r < 1) {z w : ℂ} (hne : z ≠ w) :
    -Real.log ‖1 - (r : ℂ)^2 * (fold z * conj (fold w))‖ ≤
      Real.log (scale z) + Real.log (scale w) - Real.log r - Real.log ‖z - w‖ := by
  have hzw : ‖fold z * conj (fold w)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (fold_le_one w)).trans (fold_le_one z)
  have hz := scale_pos z
  have hw := scale_pos w
  have hd : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hp : 0 < ‖1 - (r : ℂ)^2 * (fold z * conj (fold w))‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((r : ℂ)^2 * (fold z * conj (fold w)))
    rw [norm_one] at h
    exact (sub_pos.mpr (weighted_lt hr hr' (fold_le_one z) (fold_le_one w))).trans_le h
  have hv := mul_le_mul_of_nonneg_left (chord_le z w) hr.le
  have h := mul_le_mul_of_nonneg_left (contract_le hr hr' hzw) (mul_pos hz hw).le
  rw [← mul_assoc, mul_comm (scale z * scale w) r, mul_assoc] at h
  have hl := Real.log_le_log (mul_pos hr hd) (hv.trans h)
  rw [Real.log_mul hr.ne' hd.ne', Real.log_mul (mul_pos hz hw).ne' hp.ne',
    Real.log_mul hz.ne' hw.ne'] at hl
  linarith

variable {m : ℕ}

/-- Ordered pairs give twice the logarithm of the absolute Vandermonde
determinant. -/
theorem log_vandermonde {z : Fin m → ℂ} (hz : Function.Injective z) :
    (∑ i, ∑ j, if i = j then 0 else Real.log ‖z i - z j‖) =
      2 * Real.log ‖(Matrix.vandermonde z).det‖ := by
  let f (i j : Fin m) := if i < j then Real.log ‖z j - z i‖ else 0
  have hpair (i j : Fin m) :
      (if i = j then 0 else Real.log ‖z i - z j‖) = f i j + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, h.ne, h.not_gt, norm_sub_rev (z i) (z j)]
    · simp [f, h]
    · simp [f, h, h.ne', h.not_gt]
  have hn (i j : Fin m) (hj : j ∈ Ioi i) : ‖z j - z i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz.ne (mem_Ioi.mp hj).ne'))
  have hv : Real.log ‖(Matrix.vandermonde z).det‖ = ∑ i, ∑ j, f i j := by
    rw [Matrix.det_vandermonde]
    simp_rw [norm_prod]
    rw [Real.log_prod (fun i _ ↦ prod_ne_zero_iff.mpr (hn i))]
    apply sum_congr rfl
    intro i _
    rw [Real.log_prod (hn i)]
    unfold f
    rw [← sum_filter]
    congr 1
    ext j
    simp
  simp_rw [hpair, sum_add_distrib]
  rw [hv, sum_comm (f := fun i j ↦ f j i), two_mul]

/-- The finite-frequency energy of a completed sheet. The term in m²
also allows for the harmless scale factors on the diagonal. -/
theorem vandermonde_energy {z : Fin m → ℂ} (hz : Function.Injective z)
    (hr : 0 < r) (hr' : r < 1) (J : ℕ) :
    r^(2*J) * (∑ j ∈ Icc 1 J, ‖∑ i, fold (z i) ^ j‖^2 / j) ≤
      -(m : ℝ) * Real.log (1 - r^2) + 2 * m * (∑ i, Real.log (scale (z i))) -
        (m : ℝ)^2 * Real.log r - 2 * Real.log ‖(Matrix.vandermonde z).det‖ := by
  have hs := log_energy univ (fun i ↦ fold (z i)) (fun _ _ ↦ fold_le_one _) hr hr'
  have h₁ := sum_le_hasSum (Icc 1 J) (fun _ _ ↦ by positivity) hs
  have h₂ : r^(2*J) * (∑ j ∈ Icc 1 J, ‖∑ i, fold (z i) ^ j‖^2 / j) ≤
      ∑ j ∈ Icc 1 J, r^(2*j) * ‖∑ i, fold (z i) ^ j‖^2 / j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hr.le hr'.le (Nat.mul_le_mul_left 2 (mem_Icc.mp hj).2))
      (sq_nonneg _)) (Nat.cast_nonneg _)
  refine (h₂.trans h₁).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then -Real.log (1 - r^2) else 0) +
         Real.log (scale (z i)) + Real.log (scale (z j)) - Real.log r -
         (if i = j then 0 else Real.log ‖z i - z j‖)) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases h : i = j
      · subst j
        simp only [ite_true, sub_zero]
        have hscale : 0 ≤ Real.log (scale (z i)) := Real.log_nonneg (le_max_left _ _)
        linarith [diagonal_le hr hr' (z i), Real.log_nonpos hr.le hr'.le]
      · simp only [h, ite_false, zero_add]
        exact off_diagonal_le hr hr' (hz.ne h)
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, log_vandermonde hz, sum_ite_eq,
        mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      ring

private theorem cutoff_log {M : ℝ} (hM : 1 ≤ M) :
    -Real.log (1 - Real.exp (-(1 / M)) ^ 2) ≤ Real.log (2 * M) := by
  have hM' : 0 < M := by linarith
  have he : Real.exp (-(1 / M)) ^ 2 ≤ (2 / M + 1)⁻¹ := by
    rw [← Real.exp_nat_mul, show (↑(2 : ℕ) : ℝ) * -(1 / M) = -(2 / M) by push_cast; ring,
      Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp (2 / M))
  have hl : (2 * M)⁻¹ ≤ 1 - (2 / M + 1)⁻¹ := by
    field_simp
    linarith
  have h := Real.log_le_log (by positivity) (hl.trans (sub_le_sub_left he _))
  rw [Real.log_inv] at h
  linarith

/-- The estimate on one sheet before summation over all sheets.
It includes the exact determinant contribution, including its sign. -/
theorem sheet_energy {z : Fin m → ℂ} (hz : Function.Injective z)
    {M : ℝ} (hM : 1 ≤ M) {J : ℕ} (hJ : (J : ℝ) ≤ 3 * M) :
    Real.exp (-6) * (∑ j ∈ Icc 1 J, ‖∑ i, fold (z i) ^ j‖^2 / j) ≤
      (m : ℝ) * Real.log (2 * M) + 2 * m * (∑ i, Real.log (scale (z i))) +
        (m : ℝ)^2 / M - 2 * Real.log ‖(Matrix.vandermonde z).det‖ := by
  have hM' : 0 < M := by linarith
  have hr' : Real.exp (-(1 / M)) < 1 := Real.exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (by positivity))
  have h := vandermonde_energy hz (Real.exp_pos _) hr' J
  have hw : Real.exp (-6) ≤ Real.exp (-(1 / M)) ^ (2 * J) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_right hw
    (sum_nonneg fun _ _ ↦ by positivity)).trans (h.trans ?_)
  rw [Real.log_exp, mul_neg, ← mul_div_assoc, mul_one]
  linarith only [mul_le_mul_of_nonneg_left (cutoff_log hM) (Nat.cast_nonneg m)]

/-- The logarithmic main terms cancel after summing over completed sheets.
The input is a bound on the total determinant loss from Section 4,
rather than a near-maximal determinant on each sheet separately. -/
theorem completed_energy {β : Type*} [Fintype β] {z : β → Fin m → ℂ}
    (hz : ∀ b, Function.Injective (z b))
    {M R Δ : ℝ} (hM : 1 ≤ M) {J : ℕ} (hJ : (J : ℝ) ≤ 3 * M)
    (hradius : (∑ b, ∑ i, Real.log (scale (z b i))) ≤ R)
    (hdet : (Fintype.card β : ℝ) * m * Real.log M - Δ ≤
      ∑ b, 2 * Real.log ‖(Matrix.vandermonde (z b)).det‖) :
    Real.exp (-6) * (∑ b, ∑ j ∈ Icc 1 J, ‖∑ i, fold (z b i) ^ j‖^2 / j) ≤
      Δ + (Fintype.card β : ℝ) * (m * Real.log 2 + (m : ℝ)^2 / M) + 2 * m * R := by
  have hm := sum_le_sum (s := univ) (fun b _ ↦ sheet_energy (hz b) hM hJ)
  have hM' : 0 < M := by linarith
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hM'.ne'] at hm
  rw [← mul_sum] at hdet
  linarith only [hm, hdet, mul_le_mul_of_nonneg_left hradius
    (show 0 ≤ 2 * (m : ℝ) by positivity)]

variable {q : ℕ} [NeZero q]

/-- Multiplying the sheet sum by the character indexed by b separates
the sheets congruent to h modulo q. -/
def completedTransform (z : ZMod q → Fin m → ℂ) (j : ℕ) (b : ZMod q) : ℂ :=
  transform univ (fun h ↦ ∑ i, fold (z h i) ^ j) b

/-- Equal completed counts annihilate the nontrivial characters at
frequency zero, as required when the rational frequencies are rounded. -/
theorem completedTransform_zero (z : ZMod q → Fin m → ℂ) {b : ZMod q} (hb : b ≠ 0) :
    completedTransform z 0 b = 0 := by
  simp only [completedTransform, transform, pow_zero, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← mul_sum]
  rw [show (∑ h : ZMod q, ZMod.stdAddChar (b * h)) = 0 from
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hb), mul_zero]

/-- Orthogonality over the sheet labels gives the exact factor q in
the weighted estimate. -/
theorem completedTransform_energy (z : ZMod q → Fin m → ℂ) (J : ℕ) :
    (∑ b, ∑ j ∈ Icc 1 J, ‖completedTransform z j b‖ ^ 2 / j) =
      (q : ℝ) * ∑ h, ∑ j ∈ Icc 1 J, ‖∑ i, fold (z h i) ^ j‖ ^ 2 / j := by
  rw [sum_comm, sum_comm (s := univ) (t := Icc 1 J), mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← sum_div, ← sum_div, ← mul_div_assoc]
  exact congrArg (· / (j : ℝ)) (parseval univ (fun h ↦ ∑ i, fold (z h i) ^ j))

/-- A weighted dual estimate for replacing the original points by grid
points. The application takes `e j` to be the error at positive frequency j. -/
theorem dual_energy {J : ℕ} {e : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a : ℕ → ℂ, ‖∑ j ∈ Icc 1 J, a j * e j‖^2 ≤
      C * ∑ j ∈ Icc 1 J, (j : ℝ) * ‖a j‖^2) :
    (∑ j ∈ Icc 1 J, ‖e j‖^2 / j) ≤ C := by
  let a (j : ℕ) := conj (e j) / j
  let E := ∑ j ∈ Icc 1 J, ‖e j‖^2 / j
  have hE : 0 ≤ E := sum_nonneg fun _ _ ↦ by positivity
  have h₁ : (∑ j ∈ Icc 1 J, a j * e j) = (E : ℂ) := by
    unfold E
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    unfold a
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
      ← Complex.conj_mul', div_mul_eq_mul_div]
  have h₂ : (∑ j ∈ Icc 1 J, (j : ℝ) * ‖a j‖^2) = E := by
    apply sum_congr rfl
    intro j hj
    have hj' : 0 < j := (mem_Icc.mp hj).1
    unfold a
    rw [norm_div, Complex.norm_conj, Complex.norm_natCast]
    field_simp
  have h₃ := h a
  rw [h₁, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE, h₂, sq] at h₃
  change E ≤ C
  rcases hE.eq_or_lt with hE' | hE'
  · exact hE'.symm.le.trans hC
  · exact le_of_mul_le_mul_right h₃ hE'

/-- Stability of the logarithmic energy under a perturbation controlled
by the dual inequality. -/
theorem perturbed_energy {J : ℕ} {x y : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a : ℕ → ℂ, ‖∑ j ∈ Icc 1 J, a j * (y j - x j)‖^2 ≤
      C * ∑ j ∈ Icc 1 J, (j : ℝ) * ‖a j‖^2) :
    (∑ j ∈ Icc 1 J, ‖y j‖^2 / j) ≤ 2 * ((∑ j ∈ Icc 1 J, ‖x j‖^2 / j) + C) := by
  have he := dual_energy (e := fun j ↦ y j - x j) hC h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right he _) (by norm_num))
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro j _
  rw [← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hv : ‖y j‖ ≤ ‖x j‖ + ‖y j - x j‖ := by
    simpa only [add_sub_cancel] using norm_add_le (x j) (y j - x j)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2, sq_nonneg (‖x j‖ - ‖y j - x j‖)]

end Schinzel.Grid
