module

public import Schinzel.GridComparison
public import Schinzel.GridConvolutionSheets

@[expose] public section

/-!
# The two rounded estimates on a single sheet character

For a fixed character b compare the actual transform with any
proposed completion. On the major range only nonzero inputs are
charged, even when the window wraps around the end of the grid.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Real
variable {B Q q P : ℕ} [NeZero B] [NeZero q]

def roundCost (B q P : ℕ) : ℝ := (B : ℝ) ^ 2 * ((2 + 2 * π * q) ^ 2 / (8 * P))

def residual (I : Finset (ZMod B)) (b : ZMod q) (f : ZMod B → ℂ) : ℝ :=
  loss q (transform I (sheetCharacter b)) f

theorem minor_round (I : Finset (ZMod B)) (b : ZMod q) (f : ZMod B → ℂ)
    (hQ : 0 < Q) (hP : 2*(3*P)*Q^2 ≤ B) (hp : 0 < P) :
    (∑ j ∈ window B Q q, (1 / ((q:ℝ) * j)) *
      ‖coeff I (roundingShift B b + (j:ZMod B))‖^2) ≤
        2*((Q:ℝ)^2/B)*roundCost B q P + 16*((Q:ℝ)^2/B)*residual I b f +
          16*2*weightedMass q f := by
  have hq := NeZero.pos q
  have hb : 0 < (B:ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  refine round_compare q (fun j => coeff I (roundingShift B b + j)) _ f _
    (window B Q q) _ (window_inj hq) (fun j => 1 / ((q:ℝ)*j))
    (M := (Q:ℝ)^2/B) (C := 2) (by positivity) (by norm_num) ?_
    (roundingKernel_bound P b) (rational_rounding_energy I b hp) ?_
  · intro j hj
    obtain ⟨hj', _, hw, _⟩ := window_size hq hj
    refine ⟨by positivity, (div_le_div_iff₀ (by positivity) hb).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast hw.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left j hq))
  · intro j hj l hl
    obtain ⟨ha, hx, hy⟩ := window_shift hq hQ hP hj (roundingKernel_support b hl)
    refine ⟨by omega, fun hz => ?_, fun _ => ?_⟩
    · simp only [hz, radius, ZMod.valMinAbs_zero, Int.natAbs_zero] at ha
      omega
    · unfold invFreq
      rw [ite_eq_left (show q * radius ((j : ZMod B)+l) ≤ 2*B by omega),
        ← mul_div_assoc, mul_one]
      have hj' := (window_size hq hj).1
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [one_mul, mul_left_comm]
      exact_mod_cast Nat.mul_le_mul_left q hx

theorem major_round (I : Finset (ZMod B)) (b : ZMod q) (f : ZMod B → ℂ)
    (hQ : q ≤ Q) (hB : 2*Q^3 ≤ B) (hP : 2*(3*P)*Q^2 ≤ B) (hp : 0 < P)
    (hz : b ≠ 0 → f 0 = 0) :
    (∑ j ∈ nearWindow B Q q b.val, ‖coeff I (roundingShift B b + j)‖^2) ≤
      2*roundCost B q P + 16*residual I b f + 16*(2*(B:ℝ)/Q)*weightedMass q f := by
  have hq := NeZero.pos q
  have hqt := hq.trans_le hQ
  have he := round_compare q (fun j => coeff I (roundingShift B b + j))
    (transform I (sheetCharacter b)) f (roundingKernel B P b)
    (nearWindow B Q q b.val) id (Set.injOn_id _) (fun _ => 1)
    (M := 1) (C := 2*(B:ℝ)/Q) zero_le_one (by positivity)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) (roundingKernel_bound P b) (rational_rounding_energy I b hp)
  simp only [one_mul, mul_one, id_eq] at he
  apply he
  intro j hj l hl
  have ht := near_shift hQ hB hP hj (roundingKernel_support b hl)
  have hle : q * radius (j+l) ≤ 2*B := by
    refine le_trans (Nat.le_mul_of_pos_right _ hqt) ?_
    rw [Nat.mul_right_comm]
    exact ht
  refine ⟨hle, fun heq => hz (fun he' => ?_), fun hne => ?_⟩
  · subst b
    have hj' : j ≠ 0 := by simpa using (mem_filter.mp hj).2.1
    have hl' : l = 0 := by
      by_contra hl'
      exact hl (by rw [roundingKernel_zero, ite_eq_right hl'])
    exact hj' (by simpa [hl'] using heq)
  · have hpos := Nat.pos_of_ne_zero (mt (radius_eq_zero (j+l)).mp hne)
    rw [invFreq, ite_eq_left hle, ← mul_div_assoc, mul_one, one_le_div (by positivity),
      le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_right_comm q (radius (j+l)) Q).trans_le ht

end Schinzel.Grid
