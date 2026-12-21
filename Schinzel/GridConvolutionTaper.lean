module

public import Schinzel.GridConvolution
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# A finite de la Vallée Poussin cutoff

Averaging translates of the interval of radius 2P over the interval of
radius P gives a multiplier with a flat central interval. The intervals
are images in the cyclic group. No condition on the grid size is needed.
-/

noncomputable section
namespace Schinzel.Grid
open Finset
open scoped ComplexConjugate

variable {B : ℕ} [NeZero B] {P : ℕ} {l : ZMod B}

/-- Image of the integer interval [−P,P] in the cyclic grid. -/
def freqBand (B P : ℕ) [NeZero B] : Finset (ZMod B) :=
  (Icc (-(P : ℤ)) (P : ℤ)).image fun j : ℤ => (j : ZMod B)

theorem mem_freqBand_iff :
    l ∈ freqBand B P ↔ ∃ j : ℤ, -(P : ℤ) ≤ j ∧ j ≤ (P : ℤ) ∧ (j : ZMod B) = l := by
  simp only [freqBand, mem_image, mem_Icc, and_assoc]

theorem zero_mem_freqBand (B P : ℕ) [NeZero B] : 0 ∈ freqBand B P :=
  mem_freqBand_iff.mpr ⟨0, by omega, by omega, Int.cast_zero⟩

theorem card_freqBand_pos (B P : ℕ) [NeZero B] : 0 < (freqBand B P).card :=
  card_pos.mpr ⟨_, zero_mem_freqBand B P⟩

theorem add_mem_freqBand {j : ZMod B} {Q : ℕ} (hl : l ∈ freqBand B P)
    (hj : j ∈ freqBand B Q) : l + j ∈ freqBand B (P + Q) := by
  obtain ⟨u, hu, hu', rfl⟩ := mem_freqBand_iff.mp hl
  obtain ⟨v, hv, hv', rfl⟩ := mem_freqBand_iff.mp hj
  exact mem_freqBand_iff.mpr ⟨u + v, by omega, by omega, Int.cast_add ..⟩

theorem sub_mem_freqBand {j : ZMod B} {Q : ℕ} (hl : l ∈ freqBand B P)
    (hj : j ∈ freqBand B Q) : l - j ∈ freqBand B (P + Q) := by
  obtain ⟨u, hu, hu', rfl⟩ := mem_freqBand_iff.mp hl
  obtain ⟨v, hv, hv', rfl⟩ := mem_freqBand_iff.mp hj
  exact mem_freqBand_iff.mpr ⟨u - v, by omega, by omega, Int.cast_sub ..⟩

/-- Two translates of the smaller interval cover the larger one. -/
theorem card_freqBand_double (B P : ℕ) [NeZero B] :
    (freqBand B (2 * P)).card ≤ 2 * (freqBand B P).card := by
  let A := (freqBand B P).image (fun l : ZMod B => l + P)
  let D := (freqBand B P).image (fun l : ZMod B => l - P)
  have hs : freqBand B (2 * P) ⊆ A ∪ D := by
    intro l hl
    obtain ⟨u, hu, hu', rfl⟩ := mem_freqBand_iff.mp hl
    apply mem_union.mpr
    rcases le_total 0 u with h|h
    · left
      exact mem_image.mpr ⟨((u - P : ℤ) : ZMod B),
        mem_freqBand_iff.mpr ⟨u-P, by omega, by omega, rfl⟩, by simp⟩
    · right
      exact mem_image.mpr ⟨((u + P : ℤ) : ZMod B),
        mem_freqBand_iff.mpr ⟨u+P, by omega, by omega, rfl⟩, by simp⟩
  rw [two_mul (freqBand B P).card]
  exact (card_le_card hs).trans ((card_union_le A D).trans
    (Nat.add_le_add card_image_le card_image_le))

/-- The real multiplier takes values in [0,1]. -/
def plateau (P : ℕ) (l : ZMod B) : ℝ :=
  ((freqBand B P).filter fun j => l + j ∈ freqBand B (2 * P)).card / ((freqBand B P).card : ℝ)

theorem plateau_nonneg (P : ℕ) (l : ZMod B) : 0 ≤ plateau P l := by
  unfold plateau
  positivity

theorem plateau_le_one (P : ℕ) (l : ZMod B) : plateau P l ≤ 1 := by
  rw [plateau, div_le_iff₀ (Nat.cast_pos.mpr (card_freqBand_pos B P)), one_mul]
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem plateau_eq_one (hl : l ∈ freqBand B P) : plateau P l = 1 := by
  have hh (j : ZMod B) (hj : j ∈ freqBand B P) : l + j ∈ freqBand B (2 * P) := by
    rw [two_mul]
    exact add_mem_freqBand hl hj
  rw [plateau, filter_true_of_mem hh, div_self (Nat.cast_ne_zero.mpr (card_freqBand_pos B P).ne')]

theorem plateau_eq_zero (hl : l ∉ freqBand B (3 * P)) : plateau P l = 0 := by
  have hh (j : ZMod B) (hj : j ∈ freqBand B P) : l + j ∉ freqBand B (2 * P) := by
    intro hh
    have ha := sub_mem_freqBand hh hj
    rw [add_sub_cancel_right, show 2 * P + P = 3 * P by omega] at ha
    exact hl ha
  rw [plateau, filter_false_of_mem hh, card_empty, Nat.cast_zero, zero_div]

def taper (P : ℕ) (p : ZMod B → ℂ) (l : ZMod B) : ℂ := p l * plateau P l

theorem taper_eq (p : ZMod B → ℂ) (hl : l ∈ freqBand B P) : taper P p l = p l := by
  rw [taper, plateau_eq_one hl, Complex.ofReal_one, mul_one]

theorem taper_eq_zero (p : ZMod B → ℂ) (hl : l ∉ freqBand B (3 * P)) : taper P p l = 0 := by
  rw [taper, plateau_eq_zero hl, Complex.ofReal_zero, mul_zero]

/-- The inverse of the positive-frequency transform. -/
def amplitude (u : ZMod B → ℂ) (l : ZMod B) : ℂ :=
  transform univ u (-l) / (B : ℂ)

theorem transform_amplitude (u : ZMod B → ℂ) (k : ZMod B) :
    transform univ (amplitude u) k = u k := by
  have he (j : ZMod B) :
      (∑ l, (u j * ZMod.stdAddChar (-(l : ZMod B) * j)) * ZMod.stdAddChar (k * l)) =
        u j * (if k = j then (B : ℂ) else 0) := by
    rw [← orthogonality, mul_sum]
    apply sum_congr rfl
    intro l _
    rw [neg_mul, AddChar.map_neg_eq_conj, mul_comm k l]
    ring
  simp only [transform, amplitude, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  simp_rw [he]
  simp [NeZero.ne B]

end Schinzel.Grid
