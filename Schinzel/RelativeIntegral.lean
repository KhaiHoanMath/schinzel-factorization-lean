module

public import Schinzel.RelativeTrace
public import Schinzel.CoverRootHeight
public import Schinzel.IntegralPlaces

@[expose] public section

/-!
# Integrality of the rows defining the trace discriminant

At each finite place one may use either the upper coefficients
at the root, or the lower coefficients at its inverse.
-/

namespace Schinzel
open Polynomial NumberField

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [NumberField E]
    {H : K[X]} {x : E}

private theorem eval_at_unit_disc (v : FinitePlace E) {P : E[X]} (hx : v x ≤ 1)
    (hc : ∀ i, v (P.coeff i) ≤ 1) : v (P.eval x) ≤ 1 := by
  have h := finitePlace_eval_bound (p := P) v x le_rfl
  rw [max_eq_left hx, one_pow, mul_one] at h
  exact h.trans (gauss_le_of_forall v P hc)

theorem upperCut_finite_bound (v : FinitePlace E) (hx : x ≠ 0)
    (hr : aeval x H = 0) (hc : ∀ i, v (algebraMap K E (H.coeff i)) ≤ 1) (k : ℕ) :
    v (aeval x (upperCut H k)) ≤ 1 := by
  let P := H.map (algebraMap K E)
  have hp (i : ℕ) : v (P.coeff i) ≤ 1 := by rw [show P = _ from rfl, coeff_map]; exact hc i
  have hz : P.eval x = 0 := by rw [show P = _ from rfl, eval_map_algebraMap]; exact hr
  have hmap : (upperCut H k).map (algebraMap K E) = upperCut P k := by
    ext i
    simp only [coeff_map, upperCut_coeff, P]
  rw [← eval_map_algebraMap, hmap]
  by_cases h : v x ≤ 1
  · exact eval_at_unit_disc v h (fun i => by rw [upperCut_coeff]; exact hp _)
  rw [← truncation_at_root hx hz]
  have h' : v x⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  apply eval_at_unit_disc v h'
  intro i
  rw [lowerCut_coeff]
  split
  · rw [map_neg_eq_map]
    exact hp _
  · simp

theorem relativeRow_finite_bound (v : FinitePlace E) (hx : x ≠ 0)
    (hr : aeval x H = 0) (hc : ∀ i, v (algebraMap K E (H.coeff i)) ≤ 1) (i : ℕ) :
    v (aeval x (relativeRow H i)) ≤ 1 := by
  unfold relativeRow
  split
  · simp
  · exact upperCut_finite_bound v hx hr hc _

theorem relativeRow_integral (hx : x ≠ 0) (hr : aeval x H = 0)
    (hc : ∀ i, IsIntegral ℤ (algebraMap K E (H.coeff i))) (i : ℕ) :
    IsIntegral ℤ (aeval x (relativeRow H i)) := by
  have h (v : FinitePlace E) (j : ℕ) : v (algebraMap K E (H.coeff j)) ≤ 1 :=
    finitePlace_le_one_iff.mpr ⟨⟨_, hc j⟩, rfl⟩ v
  obtain ⟨y, he⟩ := finitePlace_le_one_iff.mp fun v => relativeRow_finite_bound v hx hr (h v) i
  rw [← he]
  exact y.2

end Schinzel
