module

public import Schinzel.FibrePatchIndexed

@[expose] public section

/-!
# Patch geometry for Fourier approximation
-/

namespace Schinzel.Grid
open Real Metric Polynomial

variable {J K B n P : ℕ} {F : Polynomial (ℂ[X])} {b : ℕ → ℕ}
    {d e η r w M : ℝ} {g : Fin J × Fin K → Fin n → ℂ → ℂ}
    {S : Finset (Fin n × ZMod B)} {p : S → Fin J × Fin K} {t : S → ℂ}

theorem patch_endpoints (he : 0 < e) (hde : K*e = d) (hd : J*d = 2*π)
    (i : Fin J × Fin K) : 0 ≤ patchLeft d e i ∧ patchLeft d e i + e ≤ 2*π := by
  have hd' : 0 ≤ d := hde ▸ (by positivity : 0 ≤ (K:ℝ) * e)
  obtain ⟨hl, hu⟩ := patchLeft_bounds he hde i
  have h : (i.1.val:ℝ) + 1 ≤ J := by exact_mod_cast i.1.isLt
  exact ⟨(by positivity : 0 ≤ i.1.val * d).trans hl,
    hu.trans ((mul_le_mul_of_nonneg_right h hd').trans_eq hd)⟩

theorem patch_subdisc (hr : e/2 + η ≤ r) {i : Fin J × Fin K} {x : ℝ}
    (hx : x ∈ patchWindow d e i) :
    closedBall (x:ℂ) η ⊆ closedBall (patchCenter d e i) r := by
  have hh : dist (x:ℂ) (patchCenter d e i) ≤ e/2 := by
    rw [patchCenter, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  intro z hz
  exact mem_closedBall.mpr ((dist_triangle _ (x:ℂ) _).trans
    ((add_le_add (mem_closedBall.mp hz) hh).trans ((add_comm _ _).trans_le hr)))

theorem patch_analytic (hr : e/2 + η ≤ r) {i : Fin J × Fin K} {x : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall (patchCenter d e i) r))
    (hx : x ∈ patchWindow d e i) :
    DiffContOnCl ℂ f (ball (x:ℂ) η) := by
  have hd := hf.mono (patch_subdisc hr hx)
  exact ⟨hd.mono ball_subset_closedBall, hd.continuousOn.mono closure_ball_subset_closedBall⟩

theorem GridAssignment.target_bounds [NeZero B] (h : GridAssignment F b d e η η g S p t)
    (hlog : PatchLogs F b d e r w M g) (hr : e / 2 + η ≤ r)
    (hη : 0 ≤ η) (hsize : 8 * P * (M + π + 1) ≤ B) (a : S) :
    patchLeft d e (p a) + 3*η ≤ (t a).re ∧
      (t a).re ≤ patchLeft d e (p a) + e - 3*η ∧ P * |(t a).im| ≤ 1/8 := by
  have hdist := mem_closedBall.mp (h.near a)
  rw [dist_eq_norm] at hdist
  have h₁ := (Complex.abs_re_le_norm _).trans hdist
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h₁
  refine ⟨by linarith only [h₁.1, (h.interior a).1],
    by linarith only [h₁.2, (h.interior a).2], ?_⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos B) : (0:ℝ) < B)
  have hmul := mul_le_mul_of_nonneg_left (h.radial_bound hlog hη hr a)
    (Nat.cast_nonneg (α := ℝ) P)
  linarith only [hmul, hsize]

end Schinzel.Grid
