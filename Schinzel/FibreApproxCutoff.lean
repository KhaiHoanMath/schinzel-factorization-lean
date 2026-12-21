module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

/-!
# A quantitative cutoff from repeated box averages

Start with a continuous ramp. One average gains one derivative by the
fundamental theorem of calculus. The derivative is the difference of
two translates divided by the width, so the estimate follows without
differentiating a discontinuous function.
-/

namespace Schinzel
open MeasureTheory Set

variable {r : ℝ}

private noncomputable def fibreBox (r : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in x-r..x+r, f t) / (2*r)

private theorem fibre_box_deriv {f : ℝ → ℝ} (hf : Continuous f) (r x : ℝ) :
    HasDerivAt (fibreBox r f) ((f (x+r) - f (x-r))/(2*r)) x := by
  let g (x : ℝ) := ∫ t in (0:ℝ)..x, f t
  have h (u : ℝ) : HasDerivAt g (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he : fibreBox r f = fun z => (g (z+r) - g (z-r))/(2*r) := by
    funext z
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (z-r) (μ := volume))
      (hf.intervalIntegrable (z-r) (z+r))
    unfold fibreBox g
    rw [← hh, add_sub_cancel_left]
  rw [he]
  have ha := (h (x+r)).comp x ((hasDerivAt_id' x).add_const r)
  have hb := (h (x-r)).comp x ((hasDerivAt_id' x).sub_const r)
  simpa [Function.comp_def] using (ha.sub hb).div_const (2*r)

private theorem fibre_box_norm (hr : 0 < r) {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) (x : ℝ) :
    |fibreBox r f x| ≤ 1 := by
  have h : ‖∫ t in x-r..x+r, f t‖ ≤ 1 * |x+r - (x-r)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by simpa using hf t
  have he : x+r - (x-r) = 2*r := by ring
  rw [he, abs_of_pos (by positivity), one_mul, Real.norm_eq_abs] at h
  unfold fibreBox
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*r), div_le_one (by positivity)]
  exact h

private theorem fibre_box_const (hr : 0 < r) {f : ℝ → ℝ} {x c : ℝ}
    (h : ∀ t : ℝ, |t-x| ≤ r → f t = c) : fibreBox r f x = c := by
  have he : EqOn f (fun _ => c) (uIcc (x-r) (x+r)) := by
    rw [uIcc_of_le (by linarith)]
    intro t ht
    exact h _ (abs_le.mpr (by constructor <;> linarith [ht.1,ht.2]))
  unfold fibreBox
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- Smoothing through s derivatives preserves a constant value on any
interval after removing a margin of sr on either side. -/
theorem fibre_smooth_box (hr : 0 < r) (s : ℕ) (f : ℝ → ℝ) (hc : Continuous f)
    (hb : ∀ x, |f x| ≤ 1) :
    ∃ F : ℕ → ℝ → ℝ, (∀ j ≤ s, Continuous (F j)) ∧
      (∀ j < s, ∀ x, HasDerivAt (F j) (F (j+1) x) x) ∧
      (∀ j ≤ s, ∀ x, |F j x| ≤ (1/r)^j) ∧
      ∀ x c : ℝ, (∀ t : ℝ, |t-x| ≤ s*r → f t = c) → F 0 x = c := by
  induction s with
  | zero =>
      refine ⟨fun _ => f, fun _ _ => hc, fun j hj => by omega, ?_, ?_⟩
      · intro j hj x
        rw [show j = 0 by omega, pow_zero]
        exact hb x
      · intro x c h
        exact h x (by simp)
  | succ s ih =>
      obtain ⟨F,hF,hD,hB,hC⟩ := ih
      let G : ℕ → ℝ → ℝ
        | 0 => fibreBox r (F 0)
        | j+1 => fun u => (F j (u+r) - F j (u-r))/(2*r)
      have h₀ := fibre_box_deriv (hF _ (Nat.zero_le s)) r
      refine ⟨G, ?_, ?_, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact continuous_iff_continuousAt.mpr fun x => (h₀ x).continuousAt
        | succ j =>
            have hu := hF j (by omega)
            exact ((hu.comp (continuous_id'.add continuous_const)).sub
              (hu.comp (continuous_id'.sub continuous_const))).div_const _
      · intro j hj x
        cases j with
        | zero => exact h₀ x
        | succ j =>
            have h := hD j (by omega)
            have ha := (h (x+r)).comp x ((hasDerivAt_id' x).add_const r)
            have hb' := (h (x-r)).comp x ((hasDerivAt_id' x).sub_const r)
            simpa [G, Function.comp_def] using (ha.sub hb').div_const (2*r)
      · intro j hj x
        cases j with
        | zero =>
            rw [pow_zero]
            exact fibre_box_norm hr (fun t => by simpa using hB 0 (Nat.zero_le s) t) x
        | succ j =>
            change |(_ - _)/(2*r)| ≤ _
            rw [abs_div, abs_of_pos (by positivity : 0 < 2*r), div_le_iff₀ (by positivity), pow_succ]
            refine (abs_sub _ _).trans ((add_le_add (hB j (by omega) (x+r))
              (hB j (by omega) (x-r))).trans ?_)
            apply le_of_eq
            field_simp
            ring
      · intro x c h
        apply fibre_box_const hr
        intro u hu
        apply hC u c
        intro t ht
        apply h t
        rw [Nat.cast_succ, add_mul, one_mul]
        exact (abs_sub_le _ u _).trans (add_le_add ht hu)

/-- A cutoff for [a,b], equal to one at distance at least 2η from
the endpoints and zero outside [a+η,b−η]. The construction works
even when the central interval is empty. -/
theorem fibre_cutoff (a b : ℝ) {η : ℝ} (hη : 0 < η) (s : ℕ) :
    ∃ F : ℕ → ℝ → ℝ, (∀ j ≤ s, Continuous (F j)) ∧
      (∀ j < s, ∀ x, HasDerivAt (F j) (F (j+1) x) x) ∧
      (∀ j ≤ s, ∀ x, |F j x| ≤ (4*(s+1 : ℝ)/η)^j) ∧
      (∀ x, x ≤ a+η ∨ b-η ≤ x → F 0 x = 0) ∧
      ∀ x, a+2*η ≤ x → x ≤ b-2*η → F 0 x = 1 := by
  let r := η / (4*(s+1 : ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hs : s * r ≤ η/4 := by
    unfold r
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  let f (x : ℝ) := max 0 (min 1 (min ((4*(x-a)-5*η)/(2*η)) ((4*(b-x)-5*η)/(2*η))))
  have hf : Continuous f := by unfold f; fun_prop
  have hb (x : ℝ) : |f x| ≤ 1 := by
    unfold f
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  obtain ⟨F,hF,hD,hB,hC⟩ := fibre_smooth_box hr s f hf hb
  refine ⟨F,hF,hD,?_,?_,?_⟩
  · simpa only [r,one_div,inv_div] using hB
  · intro x hx
    apply hC x 0
    intro t ht
    apply max_eq_left
    apply min_le_of_right_le
    rcases hx with h | h
    · apply min_le_of_left_le
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp ht).2]) (by positivity)
    · apply min_le_of_right_le
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp ht).1]) (by positivity)
  · intro x ha hb'
    apply hC x 1
    intro t ht
    have h₁ : 1 ≤ (4*(t-a)-5*η)/(2*η) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [(abs_le.mp ht).1])
    have h₂ : 1 ≤ (4*(b-t)-5*η)/(2*η) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [(abs_le.mp ht).2])
    unfold f
    rw [min_eq_left (le_min h₁ h₂), max_eq_right zero_le_one]

end Schinzel
