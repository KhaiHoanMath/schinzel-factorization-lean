module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Holomorphic branches through the simple points of a fibre

The derivative in the second variable is the derivative of the
specialized polynomial. At a simple root the analytic implicit
function theorem therefore gives a unique local branch. This remains
valid when a different root of the same fibre is multiple or at infinity.
-/

noncomputable section
namespace Schinzel
open Polynomial Filter
open scoped Topology ContDiff

/-- Evaluation in both coordinates, in the order (x,y). -/
def fibreEval (F : Polynomial (ℂ[X])) (p : ℂ × ℂ) : ℂ :=
  (F.map (evalRingHom p.1)).eval p.2

theorem fibreEval_contDiff (F : Polynomial (ℂ[X])) : ContDiff ℂ ω (fibreEval F) := by
  unfold fibreEval
  induction F using Polynomial.induction_on' with
  | add _ _ hp hq =>
    simp only [Polynomial.map_add, eval_add]
    exact hp.add hq
  | monomial n p =>
    simp only [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
      map_C, map_X, eval_mul, eval_pow, eval_C, eval_X, coe_evalRingHom]
    have h : ContDiff ℂ ω (fun x => p.eval x) :=
      contDiff_omega_iff_analyticOnNhd.mpr (AnalyticOnNhd.eval_polynomial p)
    exact (h.comp contDiff_fst).mul (contDiff_snd.pow n)

variable {F : Polynomial (ℂ[X])} {x y : ℂ}

theorem fibreEval_partial (F : Polynomial (ℂ[X])) (x y : ℂ) :
    fderiv ℂ (fibreEval F) (x,y) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        ((F.map (evalRingHom x)).derivative.eval y) := by
  have h := (fibreEval_contDiff F).differentiable (by simp) (x,y)
  have he := h.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  exact he.unique ((F.map (evalRingHom x)).hasFDerivAt y)

theorem fibreEval_partial_invertible
    (hd : (F.map (evalRingHom x)).derivative.eval y ≠ 0) :
    (fderiv ℂ (fibreEval F) (x,y) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
  rw [fibreEval_partial]
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      ((F.map (evalRingHom x)).derivative.eval y)⁻¹) ?_ ?_
  all_goals ext; simp [-derivative_map, hd]

/-- The branch is analytic at x, solves the equation nearby and
parametrizes the whole zero set near (x,y). -/
structure FibreGerm (F : Polynomial (ℂ[X])) (x y : ℂ) where
  branch : ℂ → ℂ
  at_base : branch x = y
  analytic : AnalyticAt ℂ branch x
  root : ∀ᶠ z in 𝓝 x, fibreEval F (z, branch z) = 0
  graph : ∀ᶠ p in 𝓝 (x,y), fibreEval F p = 0 ↔ branch p.1 = p.2

def fibreGerm (hy : fibreEval F (x,y) = 0)
    (hd : (F.map (evalRingHom x)).derivative.eval y ≠ 0) : FibreGerm F x y := by
  have hc := (fibreEval_contDiff F).contDiffAt (x := (x,y))
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := fibreEval_partial_invertible hd
  refine ⟨hc.implicitFunction hn hi, hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt, ?_, ?_⟩
  · exact (hc.eventually_apply_implicitFunction hn hi).mono fun _ h => h.trans hy
  · exact (hc.eventually_apply_eq_iff_implicitFunction hn hi).mono fun p h => by rwa [hy] at h

theorem FibreGerm.unique (g h : FibreGerm F x y) : g.branch =ᶠ[𝓝 x] h.branch := by
  have ht : Tendsto (fun z => (z, h.branch z)) (𝓝 x) (𝓝 (x,y)) := by
    have h' : Tendsto h.branch (𝓝 x) (𝓝 (h.branch x)) := h.analytic.continuousAt
    rw [h.at_base] at h'
    exact tendsto_id.prodMk_nhds h'
  filter_upwards [ht.eventually g.graph, h.root] with z hz hr
  exact hz.mp hr

theorem FibreGerm.nonvanishing (g : FibreGerm F x y) (hy : y ≠ 0) :
    ∀ᶠ z in 𝓝 x, g.branch z ≠ 0 :=
  g.analytic.continuousAt.eventually_ne (g.at_base.trans_ne hy)

end Schinzel
