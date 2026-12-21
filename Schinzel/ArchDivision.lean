module

public import Schinzel.FibreResultantLog
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-!
# Dividing out a zero on a fixed disc

The maximum modulus principle controls the quotient on the same disc.
In a smaller zero-free disc we compare the value at its centre with
a witness at a quarter of the radius. This is the form of Harnack's
inequality used for the local derivative estimate in Section 3.
-/

namespace Schinzel.Arch
open Metric Set Real
open scoped Topology

variable {f : ℂ → ℂ} {a w : ℂ} {M R r : ℝ}

theorem remove_eq (h : f a = 0) (z : ℂ) :
    (z-a)*dslope f a z = f z := sub_smul_dslope_of_zero h z

theorem remove_bound (hr : ‖a‖ ≤ r) (hR : r < R) (ha : f a = 0)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) :
    DifferentiableOn ℂ (dslope f a) (closedBall 0 R) ∧
      ∀ z ∈ closedBall 0 R, ‖dslope f a z‖ ≤ M/(R-r) := by
  have hR₀ : 0 < R := (norm_nonneg a).trans_lt (hr.trans_lt hR)
  have hmem : closedBall (0:ℂ) R ∈ 𝓝 a :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hr.trans_lt hR)))
      ball_subset_closedBall
  have hd := (Complex.differentiableOn_dslope hmem).mpr hf
  refine ⟨hd, fun z hz => ?_⟩
  rw [← closure_ball _ hR₀.ne'] at hd hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl ?_ hz
  intro v hv
  rw [frontier_ball _ hR₀.ne'] at hv
  have he : ‖v‖ = R := by simpa [mem_sphere] using hv
  have hsub : R-r ≤ ‖v-a‖ := (sub_le_sub he.ge hr).trans (norm_sub_norm_le v a)
  rw [le_div_iff₀ (sub_pos.mpr hR), mul_comm]
  refine (mul_le_mul_of_nonneg_right hsub (norm_nonneg _)).trans ?_
  rw [← norm_mul, remove_eq ha]
  exact hb _ (sphere_subset_closedBall hv)

/-- Cauchy's estimate read in the reverse direction. -/
theorem cauchy_witness (hr : 0 < r) (hR : r ≤ R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (j : ℕ) :
    ∃ w : ℂ, ‖w‖ ≤ r ∧ ‖iteratedDeriv j f 0‖ * r^j ≤ j.factorial * ‖f w‖ := by
  have h := hf.mono (closedBall_subset_closedBall hR)
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall (0:ℂ) r).exists_isMaxOn
    ⟨0,mem_closedBall_self hr.le⟩ h.continuousOn.norm
  rw [← closure_ball _ hr.ne'] at h
  exact ⟨w,mem_closedBall_zero_iff.mp hw,
    (le_div_iff₀ (pow_pos hr _)).mp (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      j hr h.diffContOnCl fun z hz => hmax (sphere_subset_closedBall hz))⟩

theorem zero_free_compare (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hb : ∀ z ∈ ball 0 r, ‖f z‖ ≤ exp M) (hne : ∀ z ∈ ball 0 r, f z ≠ 0)
    (hw : ‖w‖ ≤ r / 4) :
    -log ‖f 0‖ ≤ 2 * M - 3 * log ‖f w‖ + 2 := by
  have hz : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  have hw' : w ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨g,_,hg,he⟩ := fibre_log_lift hz (hf.analyticOnNhd isOpen_ball) hne
  have hlog (z : ℂ) (h : z ∈ ball (0:ℂ) r) : log ‖f z‖ = (g z).re := by
    rw [← he z h, Complex.norm_exp, log_exp]
  have hbound (z : ℂ) (h : z ∈ ball (0:ℂ) r) : (g z).re ≤ M := by
    rw [← hlog z h]
    exact (log_le_iff_le_exp (norm_pos_iff.mpr (hne z h))).mpr (hb z h)
  let U := M - (g 0).re + 1
  have hu : 0 < U := by unfold U; linarith [hbound 0 hz]
  have hh : MapsTo (fun z => g z - g 0) (ball (0:ℂ) r) {v | v.re ≤ U} := by
    intro z h
    change (g z - g 0).re ≤ _
    rw [Complex.sub_re]
    unfold U
    linarith [hbound z h]
  have h1 := Complex.borelCaratheodory_zero hu
    (hg.differentiableOn.sub_const (g 0)) hh hr hw' (sub_self _)
  have h2 : 2 * U * ‖w‖ / (r - ‖w‖) ≤ 2 * U / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hw hu.le]
  have h3 : (g w - g 0).re ≤ 2 * U / 3 := (Complex.re_le_norm _).trans (h1.trans h2)
  rw [Complex.sub_re] at h3
  rw [hlog 0 hz, hlog w hw']
  unfold U at h3
  linarith

end Schinzel.Arch
