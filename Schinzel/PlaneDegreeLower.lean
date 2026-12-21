module

public import Schinzel.CyclicFamily

@[expose] public section

/-!
# A degree lower bound from the discriminant

The upper bound for the discriminant of the divisor uses exactly the
ambient height term occurring in the determinant estimate. Subtracting
the two bounds therefore controls the ratio of the degrees.
-/

namespace Schinzel
open Polynomial Real

/-- If the discriminant loss per root is at most log Q, then the
degree of the divisor is at least nB/Q. -/
theorem PlaneData.degree_lower {K : Type*} [Field K] [NumberField K]
    {F G : Polynomial (K[X])} {H : K[X]} {B L n d Q : ℕ} {Dstar : ℝ}
    (D : PlaneData F G H B L n d) (hs : Squarefree H) (h0 : H.coeff 0 ≠ 0)
    (hd : 0 < d) (hQ : 0 < Q)
    (hD : (Module.finrank ℚ K : ℝ) *
      (d * log ((n : ℝ)*B) - discriminantHeight H + 2*d*planeCoefficientHeight G) ≤ d*Dstar)
    (hstar : Dstar ≤ log Q) : (n : ℝ)*B ≤ d*(Q : ℝ) := by
  by_contra! h
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hQ' : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hlog := log_lt_log (mul_pos hd' hQ') h
  rw [log_mul hd'.ne' hQ'.ne'] at hlog
  have hlarge : d * log Q <
      d * log ((n : ℝ)*B) - discriminantHeight H + 2*d*planeCoefficientHeight G := by
    linarith only [D.discriminant_le hs h0 hd, mul_lt_mul_of_pos_left hlog hd']
  have hQ₀ : 0 ≤ d * log Q := mul_nonneg hd'.le (log_nonneg (by exact_mod_cast hQ))
  have hK : 1 ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  exact (hlarge.trans_le (le_mul_of_one_le_left (hQ₀.trans hlarge.le) hK)).not_ge
    (hD.trans (mul_le_mul_of_nonneg_left hstar hd'.le))

end Schinzel
