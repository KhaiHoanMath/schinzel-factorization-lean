module

public import Schinzel.IndexedOrder

@[expose] public section

/-!
# Logarithmic loss relative to the order cutoff
-/

namespace Schinzel
open Filter Real

theorem planeOrder_log_small {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ N : ℝ in atTop, log (2*N) ≤ (planeOrder σ N : ℝ) := by
  have hδ : 0 < σ/1000 := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop hδ).def (by norm_num : (0:ℝ) < 1/2),
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 6),
    eventually_gt_atTop 0] with N h hbig hn
  have hfloor : N^(σ/1000) < (planeOrder σ N : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h
  rw [log_mul (by norm_num) hn.ne']
  linarith only [hfloor, hbig, (le_abs_self (log N)).trans h, log_le_self (by norm_num : (0:ℝ) ≤ 2)]

end Schinzel
