module

public import Schinzel.FibrePatchApproximation
public import Schinzel.FibreApproxSize

@[expose] public section

/-!
# Approximation with explicit bandwidth

The patch width, the cutoff margin and the logarithm bounds are
already fixed by the common indexing. A bound on the desired exponential
accuracy suffices to choose the order of the smooth cutoff.
-/

namespace Schinzel
open Polynomial Real NumberField Metric Grid

variable {K : Type*} [Field K] [NumberField K] {F G : Polynomial (K[X])} {H : K[X]}
    {B L n d P : ℕ} [NeZero B] {A M C₀ : ℝ} {v : InfinitePlace K}

theorem IndexedDivisor.approximate_patches_size (D : IndexedDivisor F G H B L n d M C₀ v)
    (hL : 0 < L) (hM : 12 ≤ M) (hB : (L:ℝ)*M^6 ≤ B)
    (hA : 12 ≤ A) (hc : 2*fibreFourierConstant ≤ exp A) (hp : (P:ℝ) ≤ exp A)
    (hmargin : 240*A*((L:ℝ)*M^4) ≤ P) (hsize : 8 * P * (M + π + 1) ≤ B)
    (f : Fin D.J × Fin D.P → ℂ → ℂ) :
    let w := 1 / ((L:ℝ)*M)
    let u := w / M^2
    (∀ i, DifferentiableOn ℂ (f i) (closedBall (patchCenter D.δ D.ε i) (3*u))) →
    (∀ i, ∀ z ∈ closedBall (patchCenter D.δ D.ε i) (3*u), ‖f i z‖ ≤ 2) →
    ∃ q : Fin (2*P+1) → ℂ, (∀ z : ℂ, ‖z‖ = 1 → ‖fibreLaurent q z‖ ≤ 3) ∧
      ∀ j : ↥D.T, ‖f (D.patch (D.label j)) (D.t (D.label j)) -
        fibreLaurent q (D.z j)‖ ≤ exp (-A) := by
  intro w u hf hb
  let η := u / M
  have hMpos : 0 < M := by linarith
  have hden : 0 < (L:ℝ)*M^4 := by positivity
  have hbase : (L:ℝ)*M^4 ≤ P :=
    (le_mul_of_one_le_left hden.le (by linarith only [hA] : 1 ≤ 240*A)).trans hmargin
  have hη : 0 < η := (patch_scales hL hM hB).margin_pos
  have hband : 240*A ≤ P*η := by
    rw [show η = 1 / ((L:ℝ)*M^4) by unfold η u w; field_simp, ← mul_div_assoc, mul_one]
    exact (le_div_iff₀ hden).mpr hmargin
  obtain ⟨s, _, _, ha, hlarge, hsmall⟩ := fibre_approx_size hη hA hc hp hband
  exact D.approximate_patches hL hM hB hbase hsize ha hlarge f hsmall hf hb

end Schinzel
