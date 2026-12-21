module

public import Schinzel.GridConvolutionPhase

@[expose] public section

/-!
# From sheets to rational frequencies

Partition the retained indices by their chosen representatives modulo q.
Parseval in the sheet coordinate gives exactly a factor q, both for the
completed sums and for the error caused by adding or omitting points.
-/

noncomputable section
namespace Schinzel.Grid
open Finset
variable {B q : ℕ} [NeZero B] [NeZero q]

/-- Reduction to the sheet index uses the representative in [0,B).
It does not require q to divide B. -/
def gridSheet (I : Finset (ZMod B)) (h : ZMod q) : Finset (ZMod B) :=
  I.filter fun k => (k.val : ZMod q) = h

/-- Transform in the sheet index. The second argument is the character
and the third is the input frequency within the sheet. -/
def sheetTransform (z : ZMod q → ZMod B → ℂ) (b : ZMod q) (j : ZMod B) : ℂ :=
  transform univ (fun h => z h j) b

theorem sheetCharacter_transform (I : Finset (ZMod B)) (b : ZMod q) (j : ZMod B) :
    transform I (sheetCharacter b) j =
      sheetTransform (fun h => coeff (gridSheet I h)) b j := by
  rw [transform, ← sum_fiberwise I (fun k : ZMod B => (k.val : ZMod q)), sheetTransform,
    transform]
  apply sum_congr rfl
  intro h _
  rw [coeff, gridSheet, sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [sheetCharacter, (mem_filter.mp hk).2, mul_comm]

omit [NeZero B] in
theorem sheetTransform_sub (x z : ZMod q → ZMod B → ℂ) (b : ZMod q) (j : ZMod B) :
    sheetTransform x b j - sheetTransform z b j =
      sheetTransform (fun h k => x h k - z h k) b j := by
  simp only [sheetTransform, transform, sub_mul, sum_sub_distrib]

omit [NeZero B] in
theorem sheetTransform_zero {z : ZMod q → ZMod B → ℂ} {m : ℂ}
    (hz : ∀ h, z h 0 = m) {b : ZMod q} (hb : b ≠ 0) :
    sheetTransform z b 0 = 0 := by
  simp only [sheetTransform, transform, hz, ← mul_sum]
  rw [show (∑ h : ZMod q, ZMod.stdAddChar (b * h)) = 0 from
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hb), mul_zero]

omit [NeZero B] in
theorem sheetTransform_energy (z : ZMod q → ZMod B → ℂ)
    (freq : Finset (ZMod B)) (w : ZMod B → ℝ) :
    (∑ b, ∑ j ∈ freq, w j * ‖sheetTransform z b j‖ ^ 2) =
      (q : ℝ) * ∑ h, ∑ j ∈ freq, w j * ‖z h j‖ ^ 2 := by
  rw [sum_comm, sum_comm (s := univ) (t := freq), mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, ← mul_sum, mul_left_comm (q : ℝ)]
  exact congrArg (w j * ·) (parseval univ (fun h => z h j))

theorem sheetTransform_loss (I : Finset (ZMod B)) (z : ZMod q → ZMod B → ℂ)
    (freq : Finset (ZMod B)) (w : ZMod B → ℝ) :
    (∑ b, ∑ j ∈ freq, w j *
        ‖transform I (sheetCharacter b) j - sheetTransform z b j‖ ^ 2) =
      (q : ℝ) * ∑ h, ∑ j ∈ freq, w j * ‖coeff (gridSheet I h) j - z h j‖ ^ 2 := by
  simp_rw [sheetCharacter_transform, sheetTransform_sub]
  exact sheetTransform_energy (fun h j => coeff (gridSheet I h) j - z h j) freq w

theorem sheetTransform_loss_unweighted (I : Finset (ZMod B)) (z : ZMod q → ZMod B → ℂ)
    (freq : Finset (ZMod B)) :
    (∑ b, ∑ j ∈ freq,
        ‖transform I (sheetCharacter b) j - sheetTransform z b j‖ ^ 2) =
      (q : ℝ) * ∑ h, ∑ j ∈ freq, ‖coeff (gridSheet I h) j - z h j‖ ^ 2 := by
  simpa only [one_mul] using sheetTransform_loss I z freq (fun _ => 1)

end Schinzel.Grid
