module

public import Schinzel.FibrePatchGeometry
public import Schinzel.FibreApproxJoin
public import Schinzel.FibreApproxPeriod

@[expose] public section

/-!
# One Laurent polynomial valid for every retained root

Apply the disjoint cutoff construction to the actual partition.
The bounds concern the discs carrying the branch logarithms, so
neither a periodic extension nor a separation hypothesis is needed.
-/

namespace Schinzel
open Polynomial Real NumberField Metric Grid

variable {K : Type*} [Field K] [NumberField K] {F G : Polynomial (K[X])} {H : K[X]}
    {B L n d P s : ℕ} [NeZero B] {A M C₀ : ℝ} {v : InfinitePlace K}

theorem IndexedDivisor.approximate_patches (D : IndexedDivisor F G H B L n d M C₀ v)
    (hL : 0 < L) (hM : 12 ≤ M) (hB : (L:ℝ)*M^6 ≤ B)
    (hmargin : (L:ℝ)*M^4 ≤ P) (hsize : 8 * P * (M + π + 1) ≤ B)
    (hA : 0 ≤ A) (hlarge : 2 + 3 * exp 1 ≤ exp A)
    (f : Fin D.J × Fin D.P → ℂ → ℂ) :
    let w := 1 / ((L:ℝ)*M)
    let u := w / M^2
    let η := u/M
    2*(2*(4*((s+2:ℕ)+1 : ℝ)/η))^(s+2) / (P:ℝ)^s * fibreFourierConstant ≤ exp (-(3*A)) →
    (∀ i, DifferentiableOn ℂ (f i) (closedBall (patchCenter D.δ D.ε i) (3*u))) →
    (∀ i, ∀ z ∈ closedBall (patchCenter D.δ D.ε i) (3*u), ‖f i z‖ ≤ 2) →
    ∃ q : Fin (2*P+1) → ℂ, (∀ z : ℂ, ‖z‖ = 1 → ‖fibreLaurent q z‖ ≤ 3) ∧
      ∀ j : ↥D.T, ‖f (D.patch (D.label j)) (D.t (D.label j)) -
        fibreLaurent q (D.z j)‖ ≤ exp (-A) := by
  intro w u η hsmall hf hb
  have hs : PatchScales L B M w u η := patch_scales hL hM hB
  obtain ⟨_, _, _, _, hj, hde, _, _, he₁, he₂⟩ := D.geometry
  have hr : D.ε / 2 + η ≤ 3*u := by linarith only [hs.margin_le, hs.patch_pos, he₂]
  have he := hs.patch_pos.trans_le he₁
  have hη := hs.margin_pos
  have hends := patch_endpoints he hde hj
  have hdis (i j : Fin D.J × Fin D.P) (x : ℝ)
      (hi : x ∈ patchWindow D.δ D.ε i) (hj : x ∈ patchWindow D.δ D.ε j) : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (patchWindow_disjoint he hde hn) hi hj
  obtain ⟨g, hg, hg₀, hg₁, hleft, hright, heq⟩ := fibre_join_patches
    (f := f) (a := patchLeft D.δ D.ε) (b := fun i => patchLeft D.δ D.ε i + D.ε)
    (s+2) hη (fun i => (hends i).1) (fun i => (hends i).2) hdis
    (fun i _ hx => patch_analytic hr (hf i) hx)
    (fun i _ hx z hz => hb i z (patch_subdisc hr hx hz))
  obtain ⟨V, hd, hv, h₀, hV⟩ := fibre_periodize hg hg₀ hg₁ hleft hright
  refine D.fourier_transfer hL hM hB hmargin hsize hA hlarge (by positivity) hsmall
    f V hd hv h₀ hf hb ?_
  intro i x hx
  have hl : patchLeft D.δ D.ε i + 2*η ≤ x := by linarith only [hx.1]
  have hu : x ≤ patchLeft D.δ D.ε i + D.ε - 2*η := by linarith only [hx.2]
  exact (hV x ⟨by linarith only [(hends i).1, hl, hη],
    by linarith only [(hends i).2, hu, hη]⟩).trans (heq i x hl hu)

end Schinzel
