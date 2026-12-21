module

public import Schinzel.Grid

@[expose] public section

/-!
# Rounding a Fourier frequency on a finite cyclic grid

All transforms use positive exponents. With the convention f(j+l) the
multiplier on a transformed weight is evaluated at k and the multiplier
in the transform of an arbitrary sequence is evaluated at −k.
-/

noncomputable section
namespace Schinzel.Grid
open Finset

variable {B : ℕ} [NeZero B]

/-- Convolution in the frequency index, with a positive shift. -/
def circular (c f : ZMod B → ℂ) (j : ZMod B) : ℂ :=
  ∑ l, c l * f (j + l)

theorem transform_circular (c f : ZMod B → ℂ) (k : ZMod B) :
    transform univ (circular c f) k =
      transform univ c (-k) * transform univ f k := by
  simp only [transform, circular, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight l) _ _ ?_
  intro j
  change _ = c l * ZMod.stdAddChar (-k * l) * (f (j + l) * ZMod.stdAddChar (k * (j + l)))
  rw [show k * j = -k * l + k * (j + l) by ring, AddChar.map_add_eq_mul]
  ring

variable {c w : ZMod B → ℂ} {I : Finset (ZMod B)} {s : ZMod B} {C ε : ℝ}

/-- A uniform bound for the multiplier suffices for the same operator
norm on the whole grid, with no loss in the number of frequencies. -/
theorem circular_energy (f : ZMod B → ℂ) (hc : ∀ k, ‖transform univ c k‖ ≤ C) :
    (∑ j, ‖circular c f j‖ ^ 2) ≤ C ^ 2 * ∑ j, ‖f j‖ ^ 2 := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne B))
  apply le_of_mul_le_mul_left _ hb
  rw [mul_left_comm (B : ℝ) (C ^ 2), ← parseval univ, ← parseval univ, mul_sum]
  apply sum_le_sum
  intro k _
  rw [transform_circular, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc (-k)) _)
    (sq_nonneg _)

/-- Circular convolution acts diagonally on a weighted character sum. -/
theorem circular_transform (c : ZMod B → ℂ) (I : Finset (ZMod B)) (w : ZMod B → ℂ)
    (j : ZMod B) :
    circular c (transform I w) j = transform I (fun k => w k * transform univ c k) j := by
  simp only [circular, transform, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [add_mul, AddChar.map_add_eq_mul, mul_comm k l]
  ring

theorem circular_round (c : ZMod B → ℂ) (I : Finset (ZMod B)) (w : ZMod B → ℂ)
    (s j : ZMod B) :
    coeff I (s + j) - circular c (transform I w) j =
      transform I (fun k => ZMod.stdAddChar (s * k) - w k * transform univ c k) j := by
  rw [circular_transform, coeff, transform, transform, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [add_mul, AddChar.map_add_eq_mul, sub_mul]

theorem circular_round_error (j : ZMod B)
    (h : ∀ k ∈ I, ‖ZMod.stdAddChar (s * k) - w k * transform univ c k‖ ≤ ε) :
    ‖coeff I (s + j) - circular c (transform I w) j‖ ≤ I.card * ε := by
  rw [circular_round, transform]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro k hk
  rw [norm_mul, ZMod.stdAddChar_apply (j * k), Circle.norm_coe, mul_one]
  exact h k hk

/-- Total squared error is exactly the phase error on the retained
grid indices, multiplied by the size of the ambient grid. -/
theorem circular_round_energy (c : ZMod B → ℂ) (I : Finset (ZMod B))
    (w : ZMod B → ℂ) (s : ZMod B) :
    (∑ j, ‖coeff I (s + j) - circular c (transform I w) j‖ ^ 2) =
      (B : ℝ) * ∑ k ∈ I, ‖ZMod.stdAddChar (s * k) - w k * transform univ c k‖ ^ 2 := by
  simp_rw [circular_round]
  exact parseval I _

end Schinzel.Grid
