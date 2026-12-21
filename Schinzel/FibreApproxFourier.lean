module

public import Schinzel.FibreApproxDecay
public import Schinzel.FibreApproxTruncation
public import Schinzel.FibreApproxTransfer

@[expose] public section

/-!
# A single Laurent approximation for all the patches

First truncate a periodic smooth extension of the real data. At every
target point one only has to identify this extension on the short
real diameter below it. The holomorphic functions used on different
patches need not be related.
-/

namespace Schinzel
open Real Metric

/-- A simultaneous approximation theorem with explicit size conditions.
The periodic sequence F consists of the extension and its derivatives.
The universal quantifier over f is placed after the choice of p. -/
theorem fibre_approx_fourier {P s : ℕ} {B S : ℝ}
    (hP : 0 < P) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hlarge : 2 + 3 * exp 1 ≤ exp S)
    (hsmall : B / (P:ℝ)^s * fibreFourierConstant ≤ exp (-(3*S)))
    (F : ℕ → C(AddCircle (2*π), ℂ))
    (hd : ∀ j < s+2, ∀ x ∈ Set.Ioo 0 (2*π), HasDerivAt (fun u : ℝ => F j u) (F (j+1) x) x)
    (hb : ∀ t, ‖F (s+2) t‖ ≤ B) (h₀ : ∀ t, ‖F 0 t‖ ≤ 2) :
    ∃ p : Fin (2*P+1) → ℂ, (∀ z : ℂ, ‖z‖ = 1 → ‖fibreLaurent p z‖ ≤ 3) ∧
      ∀ (f : ℂ → ℂ) (t : ℂ), P * |t.im| ≤ 1/8 →
        DifferentiableOn ℂ f (closedBall (t.re : ℂ) (1/P)) →
        (∀ z ∈ closedBall (t.re : ℂ) (1/P), ‖f z‖ ≤ 2) →
        (∀ u : ℝ, |u-t.re| ≤ 1/P → F 0 u = f u) →
        ‖f t - fibreLaurent p (Complex.exp (t*Complex.I))‖ ≤ exp (-S) := by
  let p := fibreTruncation (F 0) P
  have he (u : ℝ) :
      ‖F 0 u - fibreLaurent p (Complex.exp (u*Complex.I))‖ ≤ exp (-(3*S)) :=
    (fibre_truncation_error hP hB (fun _ hn => fibre_fourier_decay F hd hb hn) u).trans hsmall
  have hp (z : ℂ) (hz : ‖z‖ = 1) : ‖fibreLaurent p z‖ ≤ 3 := by
    have h := he z.arg
    have hez := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at hez
    rw [hez, norm_sub_rev] at h
    have hi : exp (-(3*S)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith [norm_le_norm_sub_add (fibreLaurent p z) (F 0 z.arg), h₀ z.arg]
  refine ⟨p, hp, fun f t ht hf hbound heq =>
    fibre_approx_transfer hP hS hlarge hp t ht hf hbound fun u hu => ?_⟩
  rw [← heq u hu]
  exact he u

end Schinzel
