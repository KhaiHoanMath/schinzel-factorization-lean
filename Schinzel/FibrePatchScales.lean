module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scales for solving the grid equations

Put w = 1/(L M), u = w/M² and η = u/M. The single hypothesis
L M⁶ ≤ B suffices for the patch count and the contraction estimates.
-/

namespace Schinzel.Grid
open Real

/-- The inequalities needed in passing from the coarse discs to the
logarithms on the patches and to solutions of the grid equation. -/
structure PatchScales (L B : ℕ) (M w u η : ℝ) : Prop where
  one_le : 1 ≤ M
  pos : 0 < w
  small : 8*w ≤ π
  weight : (L:ℝ) * w * M = 1
  patch_pos : 0 < u
  patch_le : u ≤ w
  margin_pos : 0 < η
  margin_le : η ≤ u
  coarse_loss : L*w ≤ 1/M
  degree_loss : (L:ℝ) ≤ B*(1/M)
  boundary_loss : η ≤ (1/M)*u
  patch_loss : 1 ≤ B*(1/M)*u
  radius : 3*u ≤ w
  oscillation : 4*M*(3*u) ≤ w
  contraction : 4*M/w < B
  margin : M + π + 1 ≤ B * η

theorem patch_scales {L B : ℕ} {M : ℝ}
    (hL : 0 < L) (hM : 12 ≤ M) (hB : (L:ℝ)*M^6 ≤ B) :
    let w := 1 / ((L:ℝ)*M)
    let u := w / M^2
    PatchScales L B M w u (u/M) := by
  let w := 1 / ((L:ℝ)*M)
  let u := w / M^2
  let η := u/M
  have hM₁ : 1 ≤ M := by linarith
  have hM₀ : 0 < M := zero_lt_one.trans_le hM₁
  have hL₀ : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hw : 0 < w := by unfold w; positivity
  have hu : 0 < u := by unfold u; positivity
  have hη : 0 < η := div_pos hu hM₀
  have hweight : (L:ℝ)*w*M = 1 := by
    rw [mul_comm (L:ℝ) w, mul_assoc]
    exact div_mul_cancel₀ _ (by positivity : (L:ℝ)*M ≠ 0)
  have hu' : u * M^2 = w := div_mul_cancel₀ _ (by positivity)
  have hη' : η * M = u := div_mul_cancel₀ _ hM₀.ne'
  have hπ : 8*w ≤ π := by
    have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hw' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL₁ hM₀.le) hw.le
    have hw'' := mul_le_mul_of_nonneg_right hM hw.le
    linarith only [hw', hw'', hw, hweight, pi_gt_three]
  have hbig : M^5 ≤ B*w := by
    calc
      _ = ((L:ℝ)*M^6)*w := by
        rw [← mul_one (M^5), ← hweight]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB hw.le
  have hηB : M^2 ≤ B*η := by
    apply le_of_mul_le_mul_right _ (pow_pos hM₀ 3)
    calc
      _ = M^5 := by ring
      _ ≤ B*w := hbig
      _ = B*η*M^3 := by rw [← hu', ← hη']; ring
  have hM₂ : 12*M ≤ M^2 := by
    simpa only [sq] using mul_le_mul_of_nonneg_right hM hM₀.le
  have hosc := mul_le_mul_of_nonneg_left hM₂ hu.le
  have hr : 3*u ≤ w := by
    have h' := mul_le_mul_of_nonneg_right hM₁ hu.le
    linarith only [hu', hosc, h', hu]
  have he : η = (1/M)*u := by rw [div_mul_eq_mul_div, one_mul]
  have hsize : M + π + 1 ≤ B*η := by linarith only [hηB, hM₂, hM, pi_lt_four]
  refine ⟨hM₁, hw, hπ, hweight, hu, by linarith only [hr, hu], hη, ?_,
    ((eq_div_iff hM₀.ne').mpr hweight).le, ?_, he.le, ?_, hr, ?_, ?_, hsize⟩
  · exact div_le_self hu.le hM₁
  · rw [← mul_div_assoc, mul_one, le_div_iff₀ hM₀]
    have h₁ : M ≤ M^6 := by simpa using pow_le_pow_right₀ hM₁ (by decide : (1:ℕ) ≤ 6)
    exact (mul_le_mul_of_nonneg_left h₁ hL₀.le).trans hB
  · change 1 ≤ B * (1/M) * u
    rw [mul_assoc, ← he]
    linarith only [hsize, hM₀, pi_pos]
  · change 4*M*(3*u) ≤ w
    linarith only [hosc, hu']
  · rw [div_lt_iff₀ hw]
    have h₂ := pow_le_pow_right₀ hM₁ (by decide : (2:ℕ) ≤ 5)
    linarith only [hbig, h₂, hM₂, hM₀]

end Schinzel.Grid
