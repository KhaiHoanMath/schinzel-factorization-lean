module

public import Schinzel.GridConvolutionVariation
public import Schinzel.GridConvolutionRounding

@[expose] public section

/-!
# Correcting bB/q to b⌊B/q⌋

The correcting phase is sampled on the fixed representatives 0,…,B−1.
It has a single possible jump, between the last index and zero.
The resulting operator has norm at most two, independently of q and P.
-/

noncomputable section
namespace Schinzel.Grid
open Finset
open scoped Real

variable {B q : ℕ} [NeZero B] [NeZero q] {P : ℕ}

def gridPhase (t : ℝ) (k : ZMod B) : ℂ :=
  Complex.exp (Complex.I * ((t * k.val : ℝ) : ℂ))

omit [NeZero B] in
private theorem norm_gridPhase (t : ℝ) (k : ZMod B) : ‖gridPhase t k‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem val_add_one_of_ne_last {k : ZMod B} (h : k ≠ -1) :
    (k + 1).val = k.val + 1 := by
  have hh : k.val + 1 < B := by
    have hlt := k.val_lt
    by_contra! hc
    have he : k.val + 1 = B := by omega
    apply h
    apply eq_neg_of_add_eq_zero_left
    rw [← ZMod.natCast_zmod_val k, ← Nat.cast_add_one, he, ZMod.natCast_self]
  have hne : B ≠ 1 := by omega
  rw [ZMod.val_add, ZMod.val_one'' hne, Nat.mod_eq_of_lt hh]

private theorem variation_gridPhase (B : ℕ) [NeZero B] (t : ℝ) :
    gridVariation (B := B) (gridPhase t) ≤ 2 + B * |t| := by
  have h (k : ZMod B) (_ : k ∈ univ) :
      ‖gridPhase t (k + 1) - gridPhase t k‖ ≤ (if k = -1 then 2 else 0) + |t| := by
    by_cases hk : k = -1
    · rw [ite_eq_left hk]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_gridPhase, norm_gridPhase]
      linarith only [abs_nonneg t]
    rw [ite_eq_right hk, zero_add]
    have he : gridPhase t (k + 1) = gridPhase t k * Complex.exp (Complex.I * (t : ℂ)) := by
      rw [gridPhase, gridPhase, val_add_one_of_ne_last hk, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he, ← mul_sub_one, norm_mul, norm_gridPhase, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)
  have hh := sum_le_sum h
  simpa only [gridVariation, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul] using hh

/-- Weight distinguishing the q sheets, with the chosen grid representatives. -/
def sheetCharacter (b : ZMod q) (k : ZMod B) : ℂ :=
  ZMod.stdAddChar (b * (k.val : ZMod q))

def roundingShift (B : ℕ) (b : ZMod q) : ZMod B :=
  ((b.val * (B / q) : ℕ) : ZMod B)

def phaseSlope (B : ℕ) (b : ZMod q) : ℝ :=
  -(2 * π * b.val * ((B % q : ℕ) : ℝ)) / ((q : ℝ) * B)

def roundingPhase (b : ZMod q) (k : ZMod B) : ℂ := gridPhase (phaseSlope B b) k

omit [NeZero B] in
theorem norm_sheetCharacter (b : ZMod q) (k : ZMod B) : ‖sheetCharacter b k‖ = 1 := by
  rw [sheetCharacter, ZMod.stdAddChar_apply, Circle.norm_coe]

omit [NeZero q] [NeZero B] in
theorem norm_roundingPhase (b : ZMod q) (k : ZMod B) : ‖roundingPhase b k‖ = 1 :=
  norm_gridPhase _ _

private theorem character_nat (D : ℕ) [NeZero D] (m : ℕ) :
    ZMod.stdAddChar (m : ZMod D) = Complex.exp (2 * π * Complex.I * m / D) :=
  ZMod.toCircle_natCast _

theorem sheetCharacter_roundingPhase (b : ZMod q) (k : ZMod B) :
    sheetCharacter b k * roundingPhase b k = ZMod.stdAddChar (roundingShift B b * k) := by
  have hb : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hr : ((B % q : ℕ) : ℂ) = (B : ℂ) - q * ((B / q : ℕ) : ℂ) := by
    apply eq_sub_of_add_eq
    exact_mod_cast Nat.mod_add_div B q
  have hw : sheetCharacter b k = ZMod.stdAddChar ((b.val * k.val : ℕ) : ZMod q) := by
    rw [sheetCharacter, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hs : roundingShift B b * k =
      ((b.val * (B / q) * k.val : ℕ) : ZMod B) := by
    rw [roundingShift, Nat.cast_mul (b.val * (B / q)), ZMod.natCast_zmod_val]
  rw [hs, hw, character_nat, character_nat, roundingPhase, gridPhase, phaseSlope, ← Complex.exp_add]
  congr 1
  push_cast
  rw [hr]
  field_simp
  ring

theorem gridVariation_roundingPhase (B : ℕ) [NeZero B] (b : ZMod q) :
    gridVariation (B := B) (roundingPhase b) ≤ 2 + 2 * π * q := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  refine (variation_gridPhase B (phaseSlope B b)).trans (add_le_add_right ?_ 2)
  rw [phaseSlope, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have h₁ : (b.val : ℝ) ≤ q := Nat.cast_le.mpr b.val_lt.le
  have h₂ : ((B % q : ℕ) : ℝ) ≤ q := Nat.cast_le.mpr (Nat.mod_lt B (NeZero.pos q)).le
  calc
    _ ≤ (B : ℝ) * ((2 * π * q * q) / (q * B)) := by gcongr
    _ = _ := by field_simp

/-- The short convolution used for one sheet character. -/
def roundingKernel (B P : ℕ) [NeZero B] (b : ZMod q) : ZMod B → ℂ :=
  taper P (amplitude (roundingPhase b))

omit [NeZero q] in
theorem roundingKernel_eq_zero (b : ZMod q) {l : ZMod B}
    (hl : l ∉ freqBand B (3 * P)) : roundingKernel B P b l = 0 :=
  taper_eq_zero _ hl

omit [NeZero q] in
theorem roundingKernel_support (b : ZMod q) {l : ZMod B}
    (hl : roundingKernel B P b l ≠ 0) : l.valMinAbs.natAbs ≤ 3 * P :=
  mem_freqBand_natAbs.mp (Classical.byContradiction fun h => hl (roundingKernel_eq_zero b h))

omit [NeZero q] in
theorem roundingKernel_bound (P : ℕ) (b : ZMod q) (k : ZMod B) :
    ‖transform univ (roundingKernel B P b) k‖ ≤ 2 := by
  simpa only [roundingKernel, mul_one] using
    transform_taper_amplitude_bound P (fun x => (norm_roundingPhase b x).le) k

/-- The trivial sheet character needs no approximation. -/
theorem roundingKernel_zero (P q : ℕ) [NeZero q] (l : ZMod B) :
    roundingKernel B P (0 : ZMod q) l = if l = 0 then 1 else 0 := by
  have hf : roundingPhase (0 : ZMod q) =
      transform univ (fun l : ZMod B => if l = 0 then (1 : ℂ) else 0) := by
    funext k
    simp [roundingPhase, phaseSlope, gridPhase, transform, AddChar.map_zero_eq_one]
  rw [roundingKernel, hf, taper, amplitude_transform]
  by_cases h : l = 0
  · rw [h, plateau_eq_one (zero_mem_freqBand B P), Complex.ofReal_one, mul_one]
  · rw [ite_eq_right h, zero_mul]

theorem circular_roundingKernel_zero (P q : ℕ) [NeZero q] (f : ZMod B → ℂ) (j : ZMod B) :
    circular (roundingKernel B P (0 : ZMod q)) f j = f j := by
  simp [circular, roundingKernel_zero]

/-- Total squared error over a full period in the frequency j. -/
theorem rational_rounding_energy (I : Finset (ZMod B)) (b : ZMod q) (hp : 0 < P) :
    (∑ j, ‖coeff I (roundingShift B b + j) -
      circular (roundingKernel B P b) (transform I (sheetCharacter b)) j‖ ^ 2) ≤
        (B : ℝ) ^ 2 * ((2 + 2 * π * q) ^ 2 / (8 * P)) := by
  refine (circular_round_taper_energy P (I := I) (fun k _ => norm_sheetCharacter b k)
    (fun k _ => sheetCharacter_roundingPhase b k)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (amplitude_tail _ hp).trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (gridVariation_nonneg _)
    (gridVariation_roundingPhase B b) 2) (by positivity)

end Schinzel.Grid
