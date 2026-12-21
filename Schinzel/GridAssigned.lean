module

public import Schinzel.CyclicFamily
public import Schinzel.OnePlaceComplex

@[expose] public section

/-!
# Retaining the indexed roots of the chosen divisor

The indexing by branches and grid points is done for F. The determinant
and the radial estimate concern the roots of a specified divisor H.
Both sets of points lie among the roots of one specialization, whose
degree is at most n B + L. Count their union before discarding any
of the labelled points.
-/

namespace Schinzel
open Polynomial NumberField Real Finset

variable {K : Type*} [Field K] {d n L B : ℕ} {F G : Polynomial (K[X])} {H : K[X]}

/-- Transfer an indexing of distinct roots from the ambient polynomial
to any prescribed subset of the roots of a divisor. -/
theorem retain_common_roots {E ι : Type*} [Field E] {p : E[X]} (hp : p ≠ 0)
    (A : Finset ι) (u : ι → E) (hu : Set.InjOn u A) (ha : ∀ i ∈ A, p.eval (u i) = 0)
    (S : Finset (Fin d)) (z : Fin d → E) (hz : Function.Injective z)
    (hs : ∀ j ∈ S, p.eval (z j) = 0) :
    ∃ (T : Finset (Fin d)) (e : ↥T ↪ ι), T ⊆ S ∧
      A.card + S.card ≤ p.natDegree + T.card ∧ ∀ j, e j ∈ A ∧ u (e j) = z j := by
  classical
  let T := S.filter fun j => z j ∈ A.image u
  have hex (j : ↥T) : ∃ i ∈ A, u i = z j :=
    mem_image.mp (mem_filter.mp j.property).2
  choose f hf hfe using hex
  have hfi : Function.Injective f := by
    intro i j h
    exact Subtype.ext (hz ((hfe i).symm.trans ((congrArg u h).trans (hfe j))))
  refine ⟨T, ⟨f, hfi⟩, filter_subset .., ?_, fun j => ⟨hf j, hfe j⟩⟩
  have he : A.image u ∩ S.image z = T.image z := by
    ext x
    constructor
    · intro h
      obtain ⟨hu', hz'⟩ := mem_inter.mp h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hz'
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, hu'⟩, rfl⟩
    · intro h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      obtain ⟨hj, hj'⟩ := mem_filter.mp hj
      exact mem_inter.mpr ⟨hj', mem_image_of_mem _ hj⟩
  have hsub : A.image u ∪ S.image z ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
    rcases mem_union.mp hx with h|h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact ha i hi
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact hs i hi
  have hc := (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' p))
  have h := card_union_add_card_inter (A.image u) (S.image z)
  rw [he, card_image_of_injective _ hz, card_image_of_injOn hu, card_image_of_injective _ hz] at h
  exact h.symm.trans_le (Nat.add_le_add_right hc _)

namespace PlaneData
variable (D : PlaneData F G H B L n d)
include D

theorem ambient_degree :
    (planeSpecialize B F).natDegree ≤ n*B+L ∧ planeSpecialize B F ≠ 0 := by
  have hf : F ≠ 0 := fun he => D.constant (by rw [he, coeff_zero])
  have hi := innerDegree_of_dvd D.ambient D.factor D.bound
  refine ⟨?_, planeSpecialize_ne_zero D.gap hi hf⟩
  rw [planeSpecialize_natDegree D.gap hi hf, D.degree, Nat.mul_comm B n]
  exact Nat.add_le_add_left (hi F.natDegree) _

variable [NumberField K]

/-- The possible excess of the degree above nB and the identically
vanishing fibres of G each cost at most L points. -/
theorem retain_labels {ι : Type*} (hs : Squarefree H) (h0 : H.coeff 0 ≠ 0)
    (σ : K →+* ℂ) (z : Fin d → ℂ) (hz : Function.Injective z)
    (hr : ∀ j, H.eval₂ σ (z j) = 0)
    (A : Finset ι) (u : ι → ℂ) (hu : Set.InjOn u A)
    (ha : ∀ i ∈ A, (planeSpecialize B F).eval₂ σ (u i) = 0) :
    ∃ (T : Finset (Fin d)) (e : ↥T ↪ ι),
      d - T.card ≤ n*B - A.card + 2*L ∧ (∀ j, e j ∈ A ∧ u (e j) = z j) ∧
      (∀ j ∈ T, G.map (eval₂RingHom σ (z j)) ≠ 0) ∧
      (∑ j ∈ T, |log ‖z j‖|) ≤ 2 * (Module.finrank ℚ K : ℝ) *
        (d * (max 0 (planeCoefficientHeight G) / ((B : ℝ) - L))) := by
  have hdv := D.divisor.trans (planeSpecialize_dvd B D.factor)
  have hsep := PerfectField.separable_iff_squarefree.mpr hs
  obtain ⟨S, hS, hreg, _⟩ := one_place_complex_nonexceptional D.ambient D.gap D.bound hdv
    hsep h0 D.size σ z hz hr
  obtain ⟨hle, hp⟩ := D.ambient_degree
  have hne : (planeSpecialize B F).map σ ≠ 0 := Polynomial.map_ne_zero hp
  obtain ⟨T, e, hT, hc, he⟩ := retain_common_roots hne
    A u hu (fun i hi => by rw [eval_map, ha i hi]) S z hz (fun j _ => by
      rw [eval_map]
      exact eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ D.divisor (hr j))
  rw [natDegree_map] at hc
  have hr' (j) (hj : j ∈ T) := (hreg j).mp (hT hj)
  refine ⟨T, e, by omega, he, hr', ?_⟩
  exact indexed_abs_log_le D.ambient D.gap D.bound hdv hsep h0 D.size σ z hz hr T hr'
    (le_max_left ..) (le_max_right ..)

end PlaneData
end Schinzel
