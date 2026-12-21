module

public import Schinzel.FibrePatchEntryValue
public import Schinzel.FibrePatchTestBound

@[expose] public section

/-!
# Laurent approximation of the normalized cyclic entries

For every truncation and residue we approximate the analytic function
on each label by one Laurent polynomial. Its coefficients are independent
of the shift, the patch and the residue of the grid index.
-/

namespace Schinzel.IndexedDivisor
open Polynomial Real NumberField Metric Grid

variable {K : Type*} [Field K] [NumberField K] {F G : Polynomial (K[X])} {H : K[X]}
    {B L n d P q : ℕ} [NeZero q] {A M C₀ : ℝ} {v : InfinitePlace K}
    (D : IndexedDivisor F G H B L n d M C₀ v)

theorem branchFunction_bound (D₀ : PlaneData F G H B L n d)
    (hL : 0 < L) (hM : 12 ≤ M) (hB : (L:ℝ)*M^6 ≤ B) (hq : (q:ℝ) ≤ L*M)
    (i : Fin n × Fin q) (r : Fin n) (p : Fin D.J × Fin D.P) :
    let w := 1 / ((L:ℝ)*M)
    let u := w / M^2
    ∀ z ∈ closedBall (patchCenter D.δ D.ε p) (3*u),
      DifferentiableAt ℂ (D.branchFunction i r p) z ∧ ‖D.branchFunction i r p z‖ ≤ 2 := by
  intro w u z hz
  have hs := patch_scales hL hM hB
  by_cases hr : r.val < n - D.b p.1.val
  · rw [branchFunction, ite_eq_left hr]
    exact branchTest_on_patch (gridResidue q i.2) D₀.gap D₀.ambient D₀.bound D₀.factor
      hs hq D.geometry.2.1 hr hz
  · rw [branchFunction, ite_eq_right hr]
    exact ⟨differentiableAt_const _, by simp⟩

theorem approximants (D₀ : PlaneData F G H B L n d)
    (hL : 0 < L) (hM : 12 ≤ M) (hB : (L:ℝ)*M^6 ≤ B)
    (hA : 12 ≤ A) (hp : (P:ℝ) ≤ exp A)
    (hmargin : 240*A*((L:ℝ)*M^4) ≤ P) (hsize : 8 * P * (M + π + 1) ≤ B)
    (hq : (q:ℝ) ≤ L*M) : D.Approximants q P A := by
  let _ : NeZero B := ⟨(hL.trans D₀.gap).ne'⟩
  intro i r
  have h := D.branchFunction_bound D₀ hL hM hB hq i r
  obtain ⟨p, hb, he⟩ := D.approximate_patches_size hL hM hB hA (fibre_fourier_constant_exp hA)
    hp hmargin hsize (D.branchFunction i r) (fun p z hz => (h p z hz).1.differentiableWithinAt)
    (fun p z hz => (h p z hz).2)
  refine ⟨p, hb, fun j hj => ?_⟩
  rw [← D.branchFunction_at i j, hj]
  exact he j

end Schinzel.IndexedDivisor
