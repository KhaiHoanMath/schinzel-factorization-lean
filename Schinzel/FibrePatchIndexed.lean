module

public import Schinzel.IndexedDivisor
public import Schinzel.FibrePatchFourier

@[expose] public section

/-!
# Laurent approximation on a selected divisor

The labels and the selection of columns are independent of the cyclic cover.
An approximating polynomial works on the whole common set T and so also on
each minor selected from those columns.
-/

namespace Schinzel
open Polynomial Real NumberField Metric Grid

variable {K : Type*} [Field K] [NumberField K] {F G : Polynomial (K[X])} {H : K[X]}
    {B L n d P s : ℕ} [NeZero B] {A M C₀ E : ℝ} {v : InfinitePlace K}

theorem IndexedDivisor.fourier_transfer (D : IndexedDivisor F G H B L n d M C₀ v)
    (hL : 0 < L) (hM : 12 ≤ M) (hB : (L:ℝ)*M^6 ≤ B)
    (hmargin : (L:ℝ)*M^4 ≤ P) (hsize : 8 * P * (M + π + 1) ≤ B)
    (hA : 0 ≤ A) (hlarge : 2 + 3 * exp 1 ≤ exp A)
    (hE : 0 ≤ E) (hsmall : E / (P:ℝ)^s * fibreFourierConstant ≤ exp (-(3*A)))
    (f : Fin D.J × Fin D.P → ℂ → ℂ)
    (V : ℕ → C(AddCircle (2*π), ℂ))
    (hd : ∀ j < s+2, ∀ x ∈ Set.Ioo 0 (2*π),
      HasDerivAt (fun u : ℝ => V j u) (V (j+1) x) x)
    (hv : ∀ t, ‖V (s+2) t‖ ≤ E) (h₀ : ∀ t, ‖V 0 t‖ ≤ 2) :
    let w := 1 / ((L:ℝ)*M)
    let u := w / M^2
    let η := u/M
    (∀ i, DifferentiableOn ℂ (f i) (closedBall (patchCenter D.δ D.ε i) (3*u))) →
    (∀ i, ∀ z ∈ closedBall (patchCenter D.δ D.ε i) (3*u), ‖f i z‖ ≤ 2) →
    (∀ i, ∀ x ∈ patchInterior D.δ D.ε (η/2) i, V 0 x = f i x) →
    ∃ q : Fin (2*P+1) → ℂ, (∀ z : ℂ, ‖z‖ = 1 → ‖fibreLaurent q z‖ ≤ 3) ∧
      ∀ j : ↥D.T, ‖f (D.patch (D.label j)) (D.t (D.label j)) -
        fibreLaurent q (D.z j)‖ ≤ exp (-A) := by
  intro w u η hf hb heq
  have hMpos : 0 < M := by linarith
  have hpos : 0 < (L:ℝ)*M^4 := by positivity
  have hP : 0 < P := Nat.cast_pos.mp (hpos.trans_le hmargin)
  have hη : 1/(P:ℝ) ≤ η := by
    rw [show η = 1 / ((L:ℝ)*M^4) by unfold η u w; field_simp]
    exact one_div_le_one_div_of_le hpos hmargin
  have hs : PatchScales L B M w u η := patch_scales hL hM hB
  obtain ⟨ha, hl, _, _, _, _, _, _, _, he⟩ := D.geometry
  have hr : D.ε / 2 + η ≤ 3*u := by linarith only [hs.margin_le, hs.patch_pos, he]
  obtain ⟨q, hq, h⟩ := ha.simultaneous_transfer hl hr hP hη hsize hA hlarge hE hsmall
    f hf hb V hd hv h₀ heq
  refine ⟨q, hq, fun j => ?_⟩
  rw [← D.agree j]
  exact h (D.label j)

end Schinzel
