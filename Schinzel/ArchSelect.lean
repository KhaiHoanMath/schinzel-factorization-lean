module

public import Schinzel.ArchLift

@[expose] public section

/-!
# Selecting a critical point

Charge the entire local sum to one point of maximum weight, with
a factor at most the number of terms. This single-valued assignment
avoids carrying multiplicities through the subsequent grouping.
-/

namespace Schinzel.Arch
open Real Finset

noncomputable def allowance (t : ℕ) (A D : ℝ) : ℝ :=
  8*(20*A) + 3*t*(400*t*A+D+log 4)

theorem allowance_ge (t : ℕ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    A ≤ allowance t A D := by
  have hl : 0 ≤ log 4 := log_nonneg (by norm_num)
  unfold allowance
  linarith only [hA,show 0 ≤ 3*(t:ℝ)*(400*t*A+D+log 4) by positivity]

variable {f fx fy : ℂ → ℂ → ℂ} {φ : ℂ → ℂ} {A D : ℝ} {t : ℕ}

theorem CriticalEstimate.select
    (h : CriticalEstimate f fx fy φ t (20*A) (400*t*A+D))
    (hl : allowance t A D < max 0 (-log ‖fx 0 0‖)) :
    ∃ z w : ℂ, ‖z‖ ≤ exp (-(400*t*A+D)) ∧ ‖w‖ ≤ exp (20*A) * ‖z‖ ∧
      f z w = 0 ∧ fx z w = 0 ∧ ‖fy 0 0‖/2 ≤ ‖fy z w‖ ∧
      max 0 (-log ‖fx 0 0‖) ≤ allowance t A D + t*log (exp (-(400*t*A+D))/‖z‖) := by
  classical
  obtain ⟨l,hlen,hz,hb⟩ := h
  let W (z : ℂ) := log (exp (-(400*t*A+D))/‖z‖)
  have hne : l.toFinset.Nonempty := by
    by_contra! he
    have h : l = [] := by simpa using he
    rw [h,List.map_nil,List.sum_nil,add_zero] at hb
    exact hl.not_ge hb
  obtain ⟨z,hm,hmax⟩ := exists_max_image l.toFinset W hne
  obtain ⟨hn,hz',hw,hf,hx,hy⟩ := hz z (List.mem_toFinset.mp hm)
  have hpos : 0 ≤ W z := log_nonneg
    ((one_le_div (norm_pos_iff.mpr hn)).mpr hz'.le)
  refine ⟨z,φ z,hz'.le,hw,hf,hx,hy,hb.trans (add_le_add le_rfl ?_)⟩
  have hs := List.sum_le_length_nsmul (l.map W) (W z) (fun x hx => by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact hmax w (List.mem_toFinset.mpr hw))
  rw [List.length_map,nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show l.length ≤ t by omega)) hpos)

end Schinzel.Arch
