module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different

@[expose] public section

/-!
# Root discriminants in a tower

The relative different contributes a positive integer factor to the
absolute discriminant. Taking roots of degree [E : ℚ] then gives
monotonicity under finite extensions.
-/

namespace Schinzel
open NumberField Module

variable (K E : Type*) [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]

theorem rootDiscr_mono : rootDiscr K ≤ rootDiscr E := by
  have hd : (discr K).natAbs ^ finrank K E ∣ (discr E).natAbs := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) E (𝓞 E)]
    exact dvd_mul_left _ _
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero E)) hd
  have he : (finrank ℚ K : ℝ)⁻¹ = (finrank K E : ℝ) * (finrank ℚ E : ℝ)⁻¹ := by
    rw [← finrank_mul_finrank ℚ K E, Nat.cast_mul, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast (finrank_pos : 0 < finrank K E).ne'), one_mul]
  rw [rootDiscr_def, rootDiscr_def, ← Int.natCast_natAbs, ← Int.natCast_natAbs,
    Int.cast_natCast, Int.cast_natCast, he, Real.rpow_natCast_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by positivity)

theorem log_rootDiscr_mono : Real.log (rootDiscr K) ≤ Real.log (rootDiscr E) := by
  apply Real.log_le_log _ (rootDiscr_mono K E)
  rw [rootDiscr_def]
  exact Real.rpow_pos_of_pos (by simpa using discr_ne_zero K) _

end Schinzel
