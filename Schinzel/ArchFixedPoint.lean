module

public import Schinzel.ArchDivision
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# A holomorphic family of contractions

The fixed points in a common closed disc are uniform limits of the
Picard iterates starting at zero. Consequently their dependence on
the complex parameter is holomorphic on the entire parameter domain.
-/

namespace Schinzel.Arch
open Metric Set Filter
open scoped NNReal Topology

variable {T : ℂ → ℂ → ℂ} {r : ℝ} {S : Set ℂ}

theorem analytic_fixed_point (hr : 0 ≤ r) (hS : IsOpen S)
    (hm : ∀ z ∈ S, MapsTo (T z) (closedBall 0 r) (closedBall 0 r))
    (hl : ∀ z ∈ S, ∀ w ∈ closedBall 0 r, ∀ v ∈ closedBall 0 r,
      ‖T z w - T z v‖ ≤ (1/2) * ‖w-v‖)
    (hd : ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ S →
      DifferentiableOn ℂ (fun z => T z (φ z)) S) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ S ∧
      ∀ z ∈ S, ‖φ z‖ ≤ r ∧ T z (φ z) = φ z := by
  have h₀ : (0:ℂ) ∈ closedBall (0:ℂ) r := mem_closedBall_self hr
  have ex : ∀ z ∈ S, ∃ w : ℂ, ‖w‖ ≤ r ∧ T z w = w := by
    intro z hz
    have h : ContractingWith (1/2 : ℝ≥0) ((hm z hz).restrict _ _ _) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w v => ?_⟩
      change dist (T z w) (T z v) ≤ _ * dist (w:ℂ) (v:ℂ)
      rw [dist_eq_norm, dist_eq_norm]
      simpa using hl z hz w w.2 v v.2
    obtain ⟨w,hw,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
      (hm z hz) h h₀ (edist_ne_top _ _)
    exact ⟨w,mem_closedBall_zero_iff.mp hw,he⟩
  choose! φ hφ using ex
  refine ⟨φ,?_,hφ⟩
  let F : ℕ → ℂ → ℂ := fun n z => (T z)^[n] 0
  have hs (n : ℕ) (z : ℂ) (hz : z ∈ S) : F n z ∈ closedBall (0:ℂ) r := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      rw [show F n.succ z = T z (F n z) from Function.iterate_succ_apply' _ _ _]
      exact hm z ‹z ∈ S› ih
  have he (n : ℕ) (z : ℂ) (hz : z ∈ S) : ‖φ z - F n z‖ ≤ (1/2:ℝ)^n * r := by
    induction n with
    | zero => simpa [F] using (hφ z hz).1
    | succ n ih =>
      have h := hl z hz (φ z) (mem_closedBall_zero_iff.mpr (hφ z hz).1) _ (hs n z hz)
      rw [(hφ z hz).2] at h
      rw [show F n.succ z = T z (F n z) from Function.iterate_succ_apply' _ _ _,pow_succ']
      exact h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by norm_num))
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)^n * r) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const r
  have hu : TendstoUniformlyOn F φ atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_eq_norm]
    exact (he n z hz).trans_lt hn
  apply hu.tendstoLocallyUniformlyOn.differentiableOn _ hS
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    have heq : F n.succ = fun z => T z (F n z) := funext fun _ => Function.iterate_succ_apply' _ _ _
    rw [heq]
    exact hd _ ih

end Schinzel.Arch
