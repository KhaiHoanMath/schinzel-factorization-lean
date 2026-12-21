module

public import Schinzel.CoverExceptionalHeight

@[expose] public section

/-!
# Normalizing the plane model at an embedding

A single scalar normalizes the coefficient mass in both variables.
This gives the simultaneous lower bound for the nonzero coefficients
used when taking horizontal means. The zero sets of every fibre, even
the identically vanishing ones, remain the same.
-/

namespace Schinzel
open Polynomial Real NumberField

variable {K : Type*} [Field K] [NumberField K] {G : Polynomial (K[X])} {L : ℕ}

theorem exists_normalized_plane (φ : K →+* ℂ) (hg : G ≠ 0)
    (hL : ∀ i, (G.coeff i).natDegree ≤ L) :
    ∃ P : Polynomial (ℂ[X]), P ≠ 0 ∧ (∀ i, (P.coeff i).natDegree ≤ L) ∧
      (∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, ‖(P.coeff i).coeff j‖) = 1 ∧
      (∀ i j, (P.coeff i).coeff j ≠ 0 →
        exp (-((Module.finrank ℚ K : ℝ) * planeCoefficientHeight G)) ≤ ‖(P.coeff i).coeff j‖) ∧
      (∀ x y : ℂ, (P.map (evalRingHom x)).eval y = 0 ↔
        ((G.map (mapRingHom φ)).map (evalRingHom x)).eval y = 0) := by
  let A := ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, ‖φ ((G.coeff i).coeff j)‖
  have hA : 0 < A := by
    refine Finset.sum_pos (fun i hi => ?_) (support_nonempty.mpr hg)
    refine Finset.sum_pos (fun j hj => ?_) (support_nonempty.mpr (mem_support_iff.mp hi))
    exact norm_pos_iff.mpr ((map_ne_zero φ).mpr (mem_support_iff.mp hj))
  let c := (A : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne')
  let P := C (C c) * G.map (mapRingHom φ)
  have hcoeff (i : ℕ) : P.coeff i = C c * (G.coeff i).map φ := by
    unfold P
    rw [coeff_C_mul, coeff_map]
    rfl
  have hcoeff' (i j : ℕ) : (P.coeff i).coeff j = c * φ ((G.coeff i).coeff j) := by
    rw [hcoeff, coeff_C_mul, coeff_map]
  have hnorm (i j : ℕ) :
      ‖(P.coeff i).coeff j‖ = ‖φ ((G.coeff i).coeff j)‖ / A := by
    rw [hcoeff', norm_mul, show ‖c‖ = A⁻¹ by
      rw [show c = (A : ℂ)⁻¹ from rfl, norm_inv, Complex.norm_real, Real.norm_of_nonneg hA.le],
      div_eq_inv_mul]
  have hfi : Function.Injective (mapRingHom φ) := Polynomial.map_injective φ φ.injective
  have hs : P.support = G.support := by
    ext i
    simp [mem_support_iff, hcoeff, hc]
  have hs' (i : ℕ) : (P.coeff i).support = (G.coeff i).support := by
    ext j
    simp [mem_support_iff, hcoeff', hc]
  refine ⟨P, mul_ne_zero (C_ne_zero.mpr (C_ne_zero.mpr hc))
    ((Polynomial.map_ne_zero_iff hfi).mpr hg), ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hcoeff]
    exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hL i))
  · simp_rw [hs, hs', hnorm, ← Finset.sum_div]
    exact div_self hA.ne'
  · intro i j hij
    rw [hnorm]
    have h : (G.coeff i).coeff j ≠ 0 := by
      intro h
      exact hij (by rw [hcoeff', h, map_zero, mul_zero])
    exact normalized_plane_coefficient_lower hL h (InfinitePlace.mk φ)
  · intro x y
    unfold P
    rw [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C]
    simp [hc]

end Schinzel
