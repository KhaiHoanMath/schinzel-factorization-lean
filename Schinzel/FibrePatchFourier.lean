module

public import Schinzel.FibrePatchTransfer
public import Schinzel.FibreApproxFourier

@[expose] public section

/-!
# Simultaneous estimates on the assigned roots

A single smooth periodic extension of a system of local functions
produces one Laurent polynomial valid at every assigned root. The
real data need agree with that extension only at distance at least
2η from the patch endpoints.
-/

namespace Schinzel.Grid
open Real Metric Polynomial

variable {J K B n P : ℕ} [NeZero B] {F : Polynomial (ℂ[X])} {b : ℕ → ℕ}
    {d e η r w M : ℝ} {g : Fin J × Fin K → Fin n → ℂ → ℂ}
    {S : Finset (Fin n × ZMod B)} {p : S → Fin J × Fin K} {t : S → ℂ}

theorem GridAssignment.simultaneous_transfer (h : GridAssignment F b d e η η g S p t)
    (hlog : PatchLogs F b d e r w M g) (hr : e / 2 + η ≤ r)
    {s : ℕ} {A D : ℝ} (hP : 0 < P) (hmargin : 1 / (P:ℝ) ≤ η)
    (hsize : 8 * P * (M + π + 1) ≤ B)
    (hA : 0 ≤ A) (hlarge : 2 + 3 * exp 1 ≤ exp A)
    (hD : 0 ≤ D) (hsmall : D / (P:ℝ)^s * fibreFourierConstant ≤ exp (-(3*A)))
    (f : Fin J × Fin K → ℂ → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (closedBall (patchCenter d e i) r))
    (hb : ∀ i, ∀ z ∈ closedBall (patchCenter d e i) r, ‖f i z‖ ≤ 2)
    (V : ℕ → C(AddCircle (2*π), ℂ))

    (hd : ∀ j < s+2, ∀ x ∈ Set.Ioo 0 (2*π),
      HasDerivAt (fun u : ℝ => V j u) (V (j+1) x) x)
    (hv : ∀ t, ‖V (s+2) t‖ ≤ D) (h₀ : ∀ t, ‖V 0 t‖ ≤ 2)
    (heq : ∀ i, ∀ x ∈ patchInterior d e (η/2) i, V 0 x = f i x) :
    ∃ q : Fin (2*P+1) → ℂ, (∀ z : ℂ, ‖z‖ = 1 → ‖fibreLaurent q z‖ ≤ 3) ∧
      ∀ a : S, ‖f (p a) (t a) - fibreLaurent q (fibreExp (t a))‖ ≤ exp (-A) := by
  let q := fibreTruncation (V 0) P
  have he (u : ℝ) :
      ‖V 0 u - fibreLaurent q (Complex.exp (u*Complex.I))‖ ≤ exp (-(3*A)) :=
    (fibre_truncation_error hP hD (fun _ hn => fibre_fourier_decay V hd hv hn) u).trans hsmall
  have hq (z : ℂ) (hz : ‖z‖ = 1) : ‖fibreLaurent q z‖ ≤ 3 := by
    have h' := he z.arg
    have hez := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at hez
    rw [hez, norm_sub_rev] at h'
    have hi : exp (-(3*A)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith [norm_le_norm_sub_add (fibreLaurent q z) (V 0 z.arg), h₀ z.arg]
  refine ⟨q, hq, fun a => h.fourier_transfer hlog hr hP hmargin hsize hA hlarge hq a
    (hf _) (hb _) ?_⟩
  intro x hx
  rw [← heq _ x hx]
  exact he x

end Schinzel.Grid
