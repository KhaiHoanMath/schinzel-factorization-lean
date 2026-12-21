module

public import Schinzel.FibreApproxCutoff
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Cutting off a bounded holomorphic function on a real interval

The Cauchy estimate controls the derivatives of the analytic data.
The binomial formula combines this estimate with the derivatives of
the cutoff. The resulting product vanishes on a neighbourhood of
both endpoints, so the function outside the interval is immaterial.
-/

namespace Schinzel
open Filter Metric Set Finset
open scoped Topology

variable {s : ℕ} {η a b : ℝ} {f : ℂ → ℂ}

private theorem fibre_cutoff_complex (a b : ℝ) (hη : 0 < η) (s : ℕ) :
    ∃ h : ℝ → ℂ, ContDiff ℝ s h ∧
      (∀ j ≤ s, ∀ x, ‖iteratedDeriv j h x‖ ≤ (4*(s+1 : ℝ)/η)^j) ∧
      (∀ x, x ≤ a+η ∨ b-η ≤ x → h x = 0) ∧
      ∀ x, a+2*η ≤ x → x ≤ b-2*η → h x = 1 := by
  obtain ⟨F,hc,hd,hb,hz,ho⟩ := fibre_cutoff a b hη s
  let h (x : ℝ) := (F 0 x : ℂ)
  have he (j : ℕ) (hj : j ≤ s) : iteratedDeriv j h = fun x => (F j x : ℂ) := by
    induction j with
    | zero => rw [iteratedDeriv_zero]
    | succ j ih =>
        rw [iteratedDeriv_succ, ih (by omega)]
        exact funext fun x => (hd j hj x).ofReal_comp.deriv
  refine ⟨h,contDiff_nat_iff_iteratedDeriv.mpr ⟨?_,?_⟩,?_,?_,?_⟩
  · intro j hj
    rw [he _ hj]
    exact Complex.continuous_ofReal.comp (hc j hj)
  · intro j hj
    rw [he _ hj.le]
    exact fun x => (hd j hj x).ofReal_comp.differentiableAt
  · intro j hj x
    rw [he _ hj, Complex.norm_real, Real.norm_eq_abs]
    exact hb j hj x
  · intro x hx
    simp [h, hz x hx]
  · intro x ha hb'
    simp [h, ho x ha hb']

private theorem fibre_restrict_analytic {x : ℝ} (hf : AnalyticAt ℂ f (x : ℂ)) (n : ℕ) :
    iteratedDeriv n (fun u : ℝ => f u) x = iteratedDeriv n f (x : ℂ) := by
  have ha (j : ℕ) : AnalyticAt ℂ (iteratedDeriv j f) (x : ℂ) := by
    induction j with
    | zero => simpa using hf
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have he (j : ℕ) :
      iteratedDeriv j (fun u : ℝ => f u) =ᶠ[𝓝 x] fun u => iteratedDeriv j f (u : ℂ) := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        apply ih.deriv.trans
        filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (ha j).eventually_analyticAt]
          with t ht
        exact ht.differentiableAt.hasDerivAt.comp_ofReal.deriv
  exact (he n).eq_of_nhds

private theorem fibre_cauchy_real {x : ℝ} (hη : 0 < η)
    (hf : DiffContOnCl ℂ f (ball (x:ℂ) η))
    (hb : ∀ z ∈ closedBall (x:ℂ) η, ‖f z‖ ≤ 2) {n : ℕ} (hn : n ≤ s) :
    ‖iteratedDeriv n (fun u : ℝ => f u) x‖ ≤ 2*(4*(s+1 : ℝ)/η)^n := by
  have ha := hf.differentiableOn.analyticAt (ball_mem_nhds (x:ℂ) hη)
  rw [fibre_restrict_analytic ha]
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hη hf
    (fun z hz => hb z (sphere_subset_closedBall hz))).trans ?_
  rw [div_pow, ← mul_div_assoc, mul_comm _ (2:ℝ)]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
  have hl : (n:ℝ) ≤ (s:ℝ) := by exact_mod_cast hn
  exact (show (n.factorial : ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) n)

private theorem fibre_product_estimate {h g : ℝ → ℂ} {x R : ℝ} (hR : 0 ≤ R)
    (hh : ContDiffAt ℝ s h x) (hg : ContDiffAt ℝ s g x)
    (hb : ∀ j ≤ s, ‖iteratedDeriv j h x‖ ≤ R^j)
    (hc : ∀ j ≤ s, ‖iteratedDeriv j g x‖ ≤ 2*R^j) :
    ‖iteratedDeriv s (h*g) x‖ ≤ 2*(2*R)^s := by
  rw [iteratedDeriv_mul hh hg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (s+1), (s.choose i : ℝ) * (2*R^s) := by
        refine sum_le_sum fun i hi => ?_
        have hil : i ≤ s := Nat.le_of_lt_succ (mem_range.mp hi)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        refine (mul_le_mul (mul_le_mul_of_nonneg_left (hb i hil) (by positivity))
          (hc (s-i) (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [mul_assoc, mul_left_comm (R^i) (2:ℝ), ← pow_add, Nat.add_sub_of_le hil]
    _ = _ := by
        rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
          mul_pow]
        ring

/-- A smooth extension on the full real line, supported inside the
patch. All prescribed values in its central interval are unchanged. -/
theorem fibre_weight (s : ℕ) (hη : 0 < η)
    (hf : ∀ x ∈ Set.Ioo a b, DiffContOnCl ℂ f (ball (x:ℂ) η))
    (hb : ∀ x ∈ Set.Ioo a b, ∀ z ∈ closedBall (x:ℂ) η, ‖f z‖ ≤ 2) :
    ∃ H : ℝ → ℂ, ContDiff ℝ s H ∧ (∀ x, ‖H x‖ ≤ 2) ∧
      (∀ x, ‖iteratedDeriv s H x‖ ≤ 2*(2*(4*(s+1 : ℝ)/η))^s) ∧
      (∀ x ∉ Set.Ioo a b, H =ᶠ[𝓝 x] fun _ => 0) ∧
      ∀ x, a+2*η ≤ x → x ≤ b-2*η → H x = f x := by
  obtain ⟨h,hd,hb',hz,ho⟩ := fibre_cutoff_complex a b hη s
  let g (x : ℝ) := f x
  have hg (x : ℝ) (hx : x ∈ Set.Ioo a b) : ContDiffAt ℝ s g x := by
    have ha := (hf x hx).differentiableOn.analyticAt (ball_mem_nhds (x:ℂ) hη)
    exact (ha.restrictScalars (𝕜 := ℝ)).contDiffAt.comp x Complex.ofRealCLM.contDiff.contDiffAt
  have hout (x : ℝ) (hx : x ∉ Set.Ioo a b) : h*g =ᶠ[𝓝 x] fun _ => 0 := by
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
    rcases hx with h₁ | h₂
    · filter_upwards [gt_mem_nhds (show x < a+η by linarith)] with y hy
      simp [hz y (.inl (le_of_lt hy))]
    · filter_upwards [lt_mem_nhds (show b-η < x by linarith)] with y hy
      simp [hz y (.inr (le_of_lt hy))]
  refine ⟨h*g, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_, hout, ?_⟩
  · intro x
    by_cases hx : x ∈ Set.Ioo a b
    · exact hd.contDiffAt.mul (hg x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hout x hx)
  · intro x
    by_cases hx : x ∈ Set.Ioo a b
    · have h₁ : ‖h x‖ ≤ 1 := by simpa using hb' 0 (Nat.zero_le s) x
      rw [Pi.mul_apply, norm_mul]
      exact (mul_le_mul h₁ (hb x hx x (mem_closedBall_self hη.le)) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    · rw [(hout x hx).eq_of_nhds, norm_zero]; norm_num
  · intro x
    by_cases hx : x ∈ Set.Ioo a b
    · exact fibre_product_estimate (by positivity) hd.contDiffAt (hg x hx)
        (fun j hj => hb' j hj x) (fun _ hj => fibre_cauchy_real hη (hf x hx) (hb x hx) hj)
    · rw [(hout x hx).iteratedDeriv_eq]
      simp
      positivity
  · intro x ha hc
    simp [ho x ha hc, g]

end Schinzel
