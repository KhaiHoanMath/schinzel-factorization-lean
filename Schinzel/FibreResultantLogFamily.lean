module

public import Schinzel.FibreResultantLog
public import Schinzel.FibreBranchSelection

@[expose] public section

/-!
# Simultaneous logarithms before solving the grid equation

The logarithm for a given label is normalized once per patch, so every
grid point of that patch uses the same representative. Exponentiating
recovers the original branch, hence different labels never coincide.
-/

namespace Schinzel
open Metric Real

theorem BoundedFibreSections.log_patch {F : Polynomial (Polynomial ℂ)}
    {m : ℕ} {c p : ℂ} {w M r : ℝ} (h : BoundedFibreSections F c w M m)
    (hw : 0 < w) (hM : 0 < M) (hp : dist p c ≤ w) (hr : r ≤ w) (hsmall : 4*M*r ≤ w) :
    ∃ g : Fin m → ℂ → ℂ, ∀ z ∈ closedBall p r,
      (∀ i, DifferentiableAt ℂ (g i) z ∧ ‖deriv (g i) z‖ ≤ 4*M/w ∧
        ‖g i z‖ ≤ M+π+1 ∧ |(g i z).im| ≤ π+1 ∧
        fibreEval F (fibreExp z, Complex.exp (g i z)) = 0) ∧
      Function.Injective (fun i => Complex.exp (g i z)) := by
  obtain ⟨y, ha, hi, he, hb⟩ := h
  choose g hg hbound using fun i => fibre_log_patch hw hM hp hr hsmall (ha i)
    (fun z hz => (he i z hz).1) (hb i)
  refine ⟨g, fun z hz => ?_⟩
  have hz' : z ∈ ball c (8*w) := mem_ball.mpr (by
    linarith [mem_closedBall.mp hz, dist_triangle z p c])
  constructor
  · intro i
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hbound i z hz
    refine ⟨h₁,h₂,h₃,h₄,?_⟩
    rw [hg i z hz']
    exact (he i z hz').2
  · intro i j hij
    exact hi z hz' (((hg i z hz').symm.trans hij).trans (hg j z hz'))

end Schinzel
