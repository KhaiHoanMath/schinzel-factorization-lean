module

public import Schinzel.FibreBranchHeight
public import Schinzel.FibreResultantSections

@[expose] public section

/-!
# Retaining holomorphic roots of controlled logarithmic size

The branch labels on different discs need not agree. On each disc
we discard precisely those whose supremum exceeds M, and reindex
the remaining family consecutively. We choose all labels before
introducing any of the cyclic covers.
-/

namespace Schinzel
open Polynomial Real Set Metric
open scoped Classical

/-- The logarithmic coordinate used to compare all cyclic covers. -/
noncomputable def fibreExp (t : ℂ) : ℂ := Complex.exp (t * Complex.I)

/-- A labelled family of holomorphic roots on the disc of radius 8w.
Their absolute logarithms are bounded on the closed disc of radius 4w. -/
def BoundedFibreSections (F : Polynomial (ℂ[X])) (c : ℂ) (w M : ℝ) (m : ℕ) : Prop :=
  ∃ y : Fin m → ℂ → ℂ, (∀ j, AnalyticOnNhd ℂ (y j) (ball c (8*w))) ∧
    (∀ t ∈ ball c (8*w), Function.Injective (fun j => y j t)) ∧
    (∀ j t, t ∈ ball c (8*w) → y j t ≠ 0 ∧ fibreEval F (fibreExp t, y j t) = 0) ∧
    ∀ j t, t ∈ closedBall c (4*w) → |log ‖y j t‖| ≤ M

private theorem fibre_labels {F : Polynomial (ℂ[X])} {c : ℂ} {w : ℝ} {m : ℕ}
    (hs : FibreSections F fibreExp (ball c (8*w)) m) :
    ∃ y : ℕ → ℂ → ℂ, (∀ j ∈ Finset.range m, AnalyticOnNhd ℂ (y j) (ball c (8*w))) ∧
      (∀ t ∈ ball c (8*w), Set.InjOn (fun j => y j t) (Finset.range m)) ∧
      ∀ j ∈ Finset.range m, ∀ t ∈ ball c (8*w),
        y j t ≠ 0 ∧ fibreEval F (fibreExp t, y j t) = 0 := by
  obtain ⟨y, ha, hi, hr⟩ := hs
  let Y := fun j : ℕ => if h : j < m then y ⟨j, h⟩ else 0
  have he (j : ℕ) (hj : j ∈ Finset.range m) : Y j = y ⟨j, Finset.mem_range.mp hj⟩ :=
    dite_eq_left (Finset.mem_range.mp hj)
  refine ⟨Y, fun j hj => by rw [he j hj]; exact ha _, ?_, ?_⟩
  · intro t ht i h₁ j h₂ h
    change Y i t = Y j t at h
    rw [he i h₁, he j h₂] at h
    exact congrArg Fin.val (hi t ht h)
  · intro j hj t ht
    rw [he j hj]
    exact hr _ _ ht

private theorem fibre_relabel {F : Polynomial (ℂ[X])} {c : ℂ} {w M : ℝ}
    (hw : 0 < w) (A : Finset ℕ) (y : ℕ → ℂ → ℂ)
    (ha : ∀ j ∈ A, AnalyticOnNhd ℂ (y j) (ball c (8*w)))
    (hinj : ∀ t ∈ ball c (8*w), Set.InjOn (fun j => y j t) A)
    (hr : ∀ j ∈ A, ∀ t ∈ ball c (8*w), y j t ≠ 0 ∧ fibreEval F (fibreExp t, y j t) = 0)
    (hM : ∀ j ∈ A, branchLogSup c w (y j) ≤ M) :
    BoundedFibreSections F c w M A.card := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  refine ⟨fun i => y (e i), fun i => ha _ (e i).property, ?_,
    fun i => hr _ (e i).property, ?_⟩
  · intro t ht i j h
    exact e.injective (Subtype.ext (hinj t ht (e i).property (e j).property h))
  · intro i t ht
    exact (le_branchLogSup hw (ha _ (e i).property)
      (fun z hz => (hr _ (e i).property z hz).1) ht).trans (hM _ (e i).property)

theorem bounded_fibre_family {K ι : Type*} [Field K] [NumberField K] {F G : Polynomial (K[X])}
    {L D : ℕ} {w M : ℝ} (ψ : K →+* ℂ) (hg : G ≠ 0)
    (hL : ∀ i, (G.coeff i).natDegree ≤ L) (hdvd : F ∣ G)
    (hw : 0 < w) (hπ : 8*w ≤ π) (hm : (L : ℝ) * w * M = 1)
    (T : Finset ι) (c : ι → ℂ) (m : ι → ℕ)
    (hcen : ∀ i ∈ T, (c i).re ∈ Icc 0 (2*π) ∧ (c i).im = 0)
    (hov : ∀ z, (T.filter fun i => z ∈ ball (c i) (8*w)).card ≤ D)
    (hsec : ∀ i, FibreSections (F.map (mapRingHom ψ)) fibreExp (ball (c i) (8*w)) (m i)) :
    ∃ d : ι → ℕ, (∀ i, d i ≤ m i ∧
      BoundedFibreSections (F.map (mapRingHom ψ)) (c i) w M (m i - d i)) ∧
      ((∑ i ∈ T, d i : ℕ) : ℝ) ≤
        16 * D * (4 * (L * (8*w)) + 2 * (Module.finrank ℚ K * planeCoefficientHeight G)) * L := by
  choose y ha hinj hr using fun i => fibre_labels (hsec i)
  let s : ι → Finset ℕ := fun i => Finset.range (m i)
  let A := fun i j => branchLogSup (c i) w (y i j)
  let d := fun i => ((s i).filter fun j => M < A i j).card
  refine ⟨d, ?_, ?_⟩
  · intro i
    let good := (s i).filter fun j => ¬ M < A i j
    have he : d i + good.card = m i :=
      (Finset.card_filter_add_card_filter_not (s := s i) (fun j => M < A i j)).trans
        (Finset.card_range _)
    refine ⟨by omega, ?_⟩
    rw [show m i - d i = good.card by omega]
    exact fibre_relabel hw good (y i)
      (fun j hj => ha i j (Finset.mem_filter.mp hj).1)
      (fun t ht => (hinj i t ht).mono (Finset.filter_subset _ _))
      (fun j hj => hr i j (Finset.mem_filter.mp hj).1)
      (fun j hj => le_of_not_gt (Finset.mem_filter.mp hj).2)
  · have hA (i : ι) (_ : i ∈ T) (j : ℕ) (hj : j ∈ s i) : 0 ≤ A i j :=
      (abs_nonneg _).trans (le_branchLogSup hw (ha i j hj)
        (fun t ht => (hr i j hj t ht).1) (mem_closedBall_self (by positivity)))
    refine count_large_branches T s A hA hw.le hm ?_
    exact branch_sumlogs_height ψ hg hL hdvd hw hπ T s c y hcen hov
      (fun i _ => ha i) (fun i _ j hj t ht => (hr i j hj t ht).1)
      (fun i _ => hinj i) (fun i _ j hj t ht => (hr i j hj t ht).2)

end Schinzel
