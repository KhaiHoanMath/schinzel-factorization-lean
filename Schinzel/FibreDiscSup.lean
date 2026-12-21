module

public import Schinzel.FibreDiscMean
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section

/-!
# Uniform cost of a nonvanishing branch

We use discs of radii 4w and 6w inside the open disc of radius 8w.
In particular no regularity assumption is made at the outer boundary.
-/

namespace Schinzel
open Real Metric Set MeasureTheory InnerProductSpace
variable {w : ℝ} {c : ℂ} {y : ℂ → ℂ}

noncomputable def branchLogSup (c : ℂ) (w : ℝ) (y : ℂ → ℂ) : ℝ :=
  sSup ((fun z => |log ‖y z‖|) '' closedBall c (4*w))

noncomputable def branchLogMass (c : ℂ) (w : ℝ) (y : ℂ → ℂ) : ℂ → ℝ :=
  (ball c (6*w)).indicator (fun z => |log ‖y z‖|)

private theorem branch_harmonic (hw : 0 < w) (ha : AnalyticOnNhd ℂ y (ball c (8*w)))
    (hn : ∀ z ∈ ball c (8*w), y z ≠ 0) :
    HarmonicOnNhd (fun z => log ‖y z‖) (closedBall c (6*w)) := by
  intro z hz
  have h : z ∈ ball c (8*w) := closedBall_subset_ball (by linarith : 6*w < 8*w) hz
  exact (ha z h).harmonicAt_log_norm (hn z h)

theorem branchLogMass_integrable (hw : 0 < w) (ha : AnalyticOnNhd ℂ y (ball c (8*w)))
    (hn : ∀ z ∈ ball c (8*w), y z ≠ 0) : Integrable (branchLogMass c w y) := by
  have hc := (branch_harmonic hw ha hn).continuousOn.abs
  exact ((hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall).integrable_indicator measurableSet_ball

theorem branchLogSup_bound (hw : 0 < w) (ha : AnalyticOnNhd ℂ y (ball c (8*w)))
    (hn : ∀ z ∈ ball c (8*w), y z ≠ 0) :
    π * (2*w) ^ 2 * branchLogSup c w y ≤ ∫ z, branchLogMass c w y z := by
  rw [branchLogMass, integral_indicator measurableSet_ball,
    ← le_div_iff₀' (by positivity : 0 < π * (2*w)^2)]
  have hmem : c ∈ closedBall c (4*w) := mem_closedBall_self (by positivity)
  refine csSup_le ⟨_, c, hmem, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [le_div_iff₀' (by positivity : 0 < π * (2*w)^2)]
  exact harmonic_disc_bound (by positivity : 0 < 2*w) (branch_harmonic hw ha hn)
    (show z ∈ closedBall c (6*w - 2*w) by rwa [show 6*w - 2*w = 4*w by ring])

theorem le_branchLogSup (hw : 0 < w) (ha : AnalyticOnNhd ℂ y (ball c (8*w)))
    (hn : ∀ z ∈ ball c (8*w), y z ≠ 0) {z : ℂ} (hz : z ∈ closedBall c (4*w)) :
    |log ‖y z‖| ≤ branchLogSup c w y := by
  have hc := (branch_harmonic hw ha hn).continuousOn.abs.mono
    (closedBall_subset_closedBall (by linarith : 4*w ≤ 6*w))
  exact le_csSup ((isCompact_closedBall _ _).image_of_continuousOn hc).bddAbove ⟨z, hz, rfl⟩

end Schinzel
