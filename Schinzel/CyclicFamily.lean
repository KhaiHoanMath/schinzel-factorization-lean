module

public import Schinzel.EvaluationCyclic
public import Schinzel.OnePlaceFactor
public import Mathlib.FieldTheory.Perfect

@[expose] public section

/-!
# A common set of roots and a family of large minors

This is the form needed before indexing the roots. We prescribe one
complex embedding and obtain one ordered set of roots for all covers.
For each q the set of admissible columns may then be chosen arbitrarily.
-/

namespace Schinzel
open Polynomial NumberField Real

variable {K : Type*} [Field K] [NumberField K]
  {F G : Polynomial (K[X])} {H : K[X]} {B L n d N Q : ℕ}

omit [NumberField K] in
/-- At the prescribed infinite place we can choose the extension to
the algebraic closure to agree exactly with its representative. -/
theorem extend_embedding (w : InfinitePlace K) :
    ∃ φ : AlgebraicClosure K →+* ℂ, φ.comp (algebraMap K (AlgebraicClosure K)) = w.embedding := by
  let _ : Algebra K ℂ := w.embedding.toAlgebra
  let ι : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨ι.toRingHom, RingHom.ext ι.commutes⟩

namespace PlaneData
variable (D : PlaneData F G H B L n d)
include D

/-- The upper bound depends only on the height of the ambient equation. -/
theorem discriminant_le (hs : Squarefree H) (h0 : H.coeff 0 ≠ 0) (hd : 0 < d) :
    discriminantHeight H ≤ d * log d + 2*d*planeCoefficientHeight G := by
  have hp := planeSpecialize_ne_zero D.gap D.bound D.ambient
  have hv := D.divisor.trans (planeSpecialize_dvd B D.factor)
  have h := discriminantHeight_le_factor hp hv (PerfectField.separable_iff_squarefree.mpr hs)
    h0 (hd.trans_eq D.size.symm)
  rwa [D.size, coefficientHeight_planeSpecialize D.gap D.bound] at h

/-- The finite version of the determinant lower bound including the cost
of discarding supplementary rows and all columns outside S. There is
no requirement on H beyond squarefreeness, positive degree and H(0) ≠ 0
in addition to the divisibility in PlaneData. -/
theorem cover_family (hs : Squarefree H) (h0 : H.coeff 0 ≠ 0)
    (hd : 0 < d) (hN : d ≤ N) (w : InfinitePlace K)
    (hc : ∀ q, 0 < q → q ≤ Q →
      Irreducible (bivariateLaurent (coverPoly (B%q) q F))) :
    ∃ z : Fin d → ℂ, Function.Injective z ∧ (∀ j, z j ≠ 0) ∧
      (∀ j, H.eval₂ w.embedding (z j) = 0) ∧
      ∀ q, 0 < q → q ≤ Q → ∀ S : Finset (Fin d),
        ∃ (I : Finset (Fin d)) (u : ↥I ↪ CoverIndices d n L q), I ⊆ S ∧
          d - I.card ≤ n*q*(4*(L+q+1)+1) + (d - S.card) ∧
          (indexedCoverMatrix B n L q G w w.embedding z I u).det ≠ 0 ∧
          d * log N - (Module.finrank ℚ K : ℝ) *
            (d * log N - discriminantHeight H + 2*d*planeCoefficientHeight G) -
            2 * ((d - I.card : ℕ) : ℝ) * log d ≤
              2 * log ‖(indexedCoverMatrix B n L q G w w.embedding z I u).det‖ := by
  have hd' := D.size
  subst d
  let : NeZero H.natDegree := ⟨hd.ne'⟩
  obtain ⟨φ, hφ⟩ := extend_embedding w
  obtain ⟨x, hx, hnx, he⟩ := one_place_roots H
    (PerfectField.separable_iff_squarefree.mpr hs) h0
  let ψ := algebraMap K (AlgebraicClosure K)
  have hw (a : K) : ‖φ (ψ a)‖ = w a := by
    change ‖(φ.comp ψ) a‖ = w a
    rw [hφ, InfinitePlace.norm_embedding_eq]
  refine ⟨φ ∘ x, φ.injective.comp hx, fun i => (map_ne_zero φ).mpr (hnx i), ?_, ?_⟩
  · intro i
    have hr := upperCut_root_of_dvd ψ (dvd_refl H) x he i
    rw [eval_map] at hr
    simpa only [hom_eval₂, ψ, hφ, map_zero, Function.comp_apply] using congrArg φ hr
  · intro q hq hQ S
    let Cq : CyclicData F G H B L n H.natDegree q := ⟨D, hc q hq hQ⟩
    obtain ⟨I, u, hsub, hcard, hdet, hl⟩ := Cq.indexed_minor hq
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd)) x hx hnx he hN w φ hw S
    rw [hφ] at hdet hl
    rw [coefficientHeight_planeSpecialize D.gap D.bound] at hl
    refine ⟨I, u, hsub, ?_, hdet, hl⟩
    have h := cover_supplement D.pos hq (d := H.natDegree) (L := L)
      (h := coverShifts H.natDegree n L q) rfl
    omega

end PlaneData
end Schinzel
