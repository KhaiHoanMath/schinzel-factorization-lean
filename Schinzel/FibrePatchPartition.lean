module

public import Schinzel.FibrePatch
public import Schinzel.FibreBranchDiscs

@[expose] public section

/-!
# Refining the coarse intervals

Each coarse interval is divided into K equal pieces of length e
between u and 2u. Before the endpoints are removed the half-open
patches cover the entire period.
-/

namespace Schinzel.Grid
open Real Set Metric

variable {J K : ℕ} {x d e u : ℝ}

theorem refine_patches (hu : 0 < u) (hud : u ≤ d) :
    ∃ (K : ℕ) (e : ℝ), 0 < K ∧ K*e = d ∧ u ≤ e ∧ e ≤ 2*u := by
  let K := ⌊d / u⌋₊
  have hk : 1 ≤ K := (Nat.one_le_floor_iff _).mpr ((le_div_iff₀ hu).mpr (by simpa))
  have hk' : 1 ≤ (K : ℝ) := by exact_mod_cast hk
  have hp := zero_lt_one.trans_le hk'
  refine ⟨K, d / K, hk, mul_div_cancel₀ _ hp.ne', ?_, ?_⟩
  · rw [le_div_iff₀ hp, mul_comm]
    exact (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg (hu.le.trans hud) hu.le))
  · rw [div_le_iff₀ hp]
    have h := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one (d/u))
    have h' := mul_le_mul_of_nonneg_right hk' hu.le
    unfold K at *
    linarith

private theorem interval_index (hd : 0 < d) (hx : 0 ≤ x) (hx' : x < J*d) :
    ∃ i : Fin J, i.val*d ≤ x ∧ x < i.val*d + d := by
  have hl := Nat.floor_le (div_nonneg hx hd.le)
  have hi := hl.trans_lt ((div_lt_iff₀ hd).mpr hx')
  refine ⟨⟨_, Nat.cast_lt.mp hi⟩, (le_div_iff₀ hd).mp hl, ?_⟩
  simpa only [add_mul, one_mul] using (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x/d))

theorem patch_cover (hd : 0 < d) (he : 0 < e) (hde : K*e = d) (hj : J*d = 2*π)
    (hx : 0 ≤ x ∧ x < 2*π) :
    ∃ p : Fin J × Fin K, patchLeft d e p ≤ x ∧ x < patchLeft d e p + e := by
  obtain ⟨i, hi, hi'⟩ := interval_index hd hx.1 (hx.2.trans_eq hj.symm)
  obtain ⟨j, hj, hj'⟩ := interval_index he (sub_nonneg.mpr hi)
    (show x - i.val*d < K*e by linarith)
  refine ⟨(i,j), ?_⟩
  simp only [patchLeft]
  constructor <;> linarith

end Schinzel.Grid
