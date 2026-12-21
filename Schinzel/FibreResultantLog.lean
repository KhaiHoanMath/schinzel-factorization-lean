module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# A normalized logarithm on a patch

Lift the branch through the exponential covering, choosing the
principal argument at the midpoint of the patch. The real part
of the lift is bounded by M. Applying Borel–Carathéodory to the
difference from its value at a nearby point gives the derivative
bound 4M/w and controls the variation of the argument on the patch.
-/

namespace Schinzel
open Metric Set Filter
open scoped Topology

variable {y g : ℂ → ℂ} {c p : ℂ} {R w M r : ℝ}

/-- The principal normalization is imposed at p alone. The lift is
analytic on the entire disc even if y crosses the negative real axis. -/
theorem fibre_log_lift (hp : p ∈ ball c R) (ha : AnalyticOnNhd ℂ y (ball c R))
    (hne : ∀ z ∈ ball c R, y z ≠ 0) :
    ∃ g : ℂ → ℂ, g p = Complex.log (y p) ∧ AnalyticOnNhd ℂ g (ball c R) ∧
      ∀ z ∈ ball c R, Complex.exp (g z) = y z := by
  let U := ball c R
  let := (convex_ball c R).contractibleSpace ⟨p,hp⟩
  let := (isOpen_ball (x := c) (ε := R)).locallyPathConnectedSpace
  let f : C(U, ℂ) := ⟨fun z => y z, ha.continuousOn.domRestrict⟩
  obtain ⟨v, ⟨hv, he⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
      (a₀ := ⟨p,hp⟩) (e₀ := Complex.log (y p)) (Complex.exp_log (hne p hp))
      (fun z => hne _ z.property)
  classical
  let g (z : ℂ) := if h : z ∈ U then v ⟨z,h⟩ else 0
  have hg (z : ℂ) (hz : z ∈ U) : g z = v ⟨z,hz⟩ := dite_eq_left hz
  have hc : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact v.continuous.congr fun t => (hg _ t.property).symm
  have hs (z : ℂ) (hz : z ∈ U) : Complex.exp (g z) = y z := by
    rw [hg z hz]
    exact congrFun he ⟨z,hz⟩
  refine ⟨g, (hg p hp).trans hv, ?_, hs⟩
  intro z hz
  have hlog : AnalyticAt ℂ (fun t => Complex.log (y t / y z) + g z) z := by
    have hd : AnalyticAt ℂ (fun t => y t / y z) z :=
      (ha z hz).div analyticAt_const (hne z hz)
    exact (hd.clog (by simp [hne z hz])).add analyticAt_const
  have hcont : ContinuousAt (fun t => ‖g t - g z‖) z :=
    ((hc.continuousAt (isOpen_ball.mem_nhds hz)).sub continuousAt_const).norm
  have hsmall : ∀ᶠ t in 𝓝 z, ‖g t - g z‖ < Real.pi :=
    hcont.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  apply hlog.congr
  filter_upwards [isOpen_ball.mem_nhds hz, hsmall] with t ht h
  have him := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt h)
  rw [← hs t ht, ← hs z hz, ← Complex.exp_sub, Complex.log_exp him.1 him.2.le, sub_add_cancel]

/-- A local Lipschitz estimate with an absolute constant, valid
uniformly at all centres in the disc of radius 2w. -/
theorem fibre_log_lip (hw : 0 < w) (hM : 0 < M) (hp : dist p c ≤ 2*w)
    (ha : AnalyticOnNhd ℂ g (ball c (8*w))) (hb : ∀ z ∈ closedBall c (4*w), |(g z).re| ≤ M)
    (z : ℂ) (hz : dist z p ≤ w) : ‖g z - g p‖ ≤ 4*M/w * ‖z-p‖ := by
  let f (u : ℂ) := g (u+p) - g p
  have hinner (u : ℂ) (hu : u ∈ ball 0 (2*w)) : dist (u+p) c ≤ 4*w := by
    refine (dist_triangle _ p _).trans ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    linarith [mem_ball_zero_iff.mp hu]
  have hf : DifferentiableOn ℂ f (ball 0 (2*w)) := by
    intro u hu
    have hm : u+p ∈ ball c (8*w) := mem_ball.mpr (by linarith [hinner u hu])
    have had : DifferentiableAt ℂ (fun u : ℂ => u+p) u := by fun_prop
    exact (((ha _ hm).differentiableAt.comp u had).sub_const (g p)).differentiableWithinAt
  have hh : MapsTo f (ball 0 (2*w)) {z | z.re ≤ 2*M} := by
    intro u hu
    have h₁ := abs_le.mp (hb _ (mem_closedBall.mpr (hinner u hu)))
    have h₂ := abs_le.mp (hb p (mem_closedBall.mpr (by linarith)))
    change (g (u+p) - g p).re ≤ 2*M
    rw [Complex.sub_re]
    linarith
  rw [dist_eq_norm] at hz
  have h := Complex.borelCaratheodory_zero (M := 2*M) (by positivity) hf hh
    (by positivity) (z := z-p) (mem_ball_zero_iff.mpr (by linarith)) (by simp [f])
  dsimp only [f] at h
  rw [sub_add_cancel] at h
  refine h.trans ?_
  calc
    _ ≤ 2 * (2*M) * ‖z-p‖ / w := div_le_div_of_nonneg_left (by positivity) hw (by linarith)
    _ = _ := by ring

/-- Uniform bounds for the normalized logarithm on a patch. The centre
p lies within w of the disc centre c. The condition 4Mr ≤ w ensures
that the imaginary part varies by at most one on the patch. -/
theorem fibre_log_patch (hw : 0 < w) (hM : 0 < M) (hp : dist p c ≤ w)
    (hr : r ≤ w) (hsmall : 4*M*r ≤ w) (ha : AnalyticOnNhd ℂ y (ball c (8*w)))
    (hne : ∀ z ∈ ball c (8*w), y z ≠ 0)
    (hb : ∀ z ∈ closedBall c (4*w), |Real.log ‖y z‖| ≤ M) :
    ∃ g : ℂ → ℂ, (∀ z ∈ ball c (8*w), Complex.exp (g z) = y z) ∧
      ∀ z ∈ closedBall p r, DifferentiableAt ℂ g z ∧ ‖deriv g z‖ ≤ 4*M/w ∧
        ‖g z‖ ≤ M+Real.pi+1 ∧ |(g z).im| ≤ Real.pi+1 := by
  have hpc : p ∈ ball c (8*w) := mem_ball.mpr (by linarith)
  obtain ⟨g, hgp, hg, hexp⟩ := fibre_log_lift hpc ha hne
  have hre (z) (hz : z ∈ closedBall c (4*w)) : |(g z).re| ≤ M := by
    have hz' : z ∈ ball c (8*w) := mem_ball.mpr (by linarith [mem_closedBall.mp hz])
    have h := hb z hz
    rwa [← hexp z hz', Complex.norm_exp, Real.log_exp] at h
  have harg : |(g p).im| ≤ Real.pi := by
    rw [hgp, Complex.log_im]
    exact Complex.abs_arg_le_pi _
  refine ⟨g, hexp, ?_⟩
  intro z hz
  have hzp := mem_closedBall.mp hz
  have hzc : dist z c ≤ 2*w := by linarith [dist_triangle z p c]
  have hD : ‖deriv g z‖ ≤ 4*M/w := by
    apply norm_deriv_le_of_lip' (by positivity)
    filter_upwards [ball_mem_nhds z hw] with u hu
    exact fibre_log_lip hw hM hzc hg hre u (mem_ball.mp hu).le
  have hdiff : ‖g z - g p‖ ≤ 1 := by
    refine (fibre_log_lip hw hM (show dist p c ≤ 2*w by linarith) hg hre z
      (hzp.trans hr)).trans ?_
    rw [div_mul_eq_mul_div, div_le_one hw]
    exact (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm] : ‖z-p‖ ≤ r)
      (by positivity : 0 ≤ 4*M)).trans hsmall
  have him : |(g z).im| ≤ Real.pi+1 := by
    have h := (Complex.abs_im_le_norm _).trans hdiff
    rw [Complex.sub_im] at h
    rw [abs_le] at h harg ⊢
    constructor <;> linarith
  refine ⟨(hg z (mem_ball.mpr (by linarith))).differentiableAt, hD, ?_, him⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (by linarith [hre z (mem_closedBall.mpr (by linarith))])

end Schinzel
