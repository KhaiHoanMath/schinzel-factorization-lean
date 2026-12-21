module

public import Schinzel.ArchOrbitCost

@[expose] public section

/-!
# Covering a finite set of critical points by algebraic orbits

Neither disjointness nor minimal fields of definition are required.
Each embedding of the chosen field pays for at most one mark.
-/

namespace Schinzel.Arch
open Real Finset NumberField Module

variable {ι α β : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ}
variable {V : Finset (Mark ι)} {H : ℝ}

private theorem sum_cover (u : Finset α) (v : Finset β) (f : α → β) (g : β → ℝ)
    (hg : ∀ b, 0 ≤ g b) (hc : ∀ b ∈ v, ∃ a ∈ u, f a = b) :
    ∑ b ∈ v, g b ≤ ∑ a ∈ u, g (f a) := by
  classical
  have h : v ⊆ u.image f := fun b hb => mem_image.mpr (hc b hb)
  refine (sum_le_sum_of_subset_of_nonneg h (fun b _ _ => hg b)).trans ?_
  rw [← sum_fiberwise_of_maps_to (show ∀ a ∈ u, f a ∈ u.image f from
    fun _ ha => mem_image_of_mem f ha)]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact single_le_sum (f := fun a => g (f a)) (fun a _ => hg _) (mem_filter.mpr ⟨ha,rfl⟩)

/-- A finite list of algebraic orbits covering the specified marks. -/
structure Catalogue (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) (V : Finset (Mark ι)) where
  Index : Type
  support : Finset Index
  K : Index → Type
  [field : ∀ i, Field (K i)]
  [number : ∀ i, NumberField (K i)]
  orbit : ∀ i, Orbit (K i) s n c
  cover : ∀ R ∈ V, ∃ i ∈ support, ∃ σ, (orbit i).mark σ = R

attribute [instance] Catalogue.field Catalogue.number

namespace Catalogue

noncomputable def total (U : Catalogue s n c V) (H : ℝ) : ℝ :=
  ∑ i ∈ U.support, (finrank ℚ (U.K i):ℝ) * (U.orbit i).heightCost H

theorem bound (U : Catalogue s n c V) (hH : 0 ≤ H) :
    ∑ R ∈ V, R.cost s n c H ≤ U.total H := by
  classical
  let E := U.support.sigma (fun i => (univ : Finset (U.K i →+* ℂ)))
  let f (p : Σ i, U.K i →+* ℂ) := (U.orbit p.1).mark p.2
  have hc (R : Mark ι) (hR : R ∈ V) : ∃ p ∈ E, f p = R := by
    obtain ⟨i,hi,σ,he⟩ := U.cover R hR
    exact ⟨⟨i,σ⟩,mem_sigma.mpr ⟨hi,mem_univ _⟩,he⟩
  refine (sum_cover E V f (fun R => R.cost s n c H)
    (fun R => R.cost_nonneg _ _ _ hH) hc).trans ?_
  unfold E
  rw [sum_sigma]
  exact sum_le_sum fun i _ => (U.orbit i).sum_cost H

end Catalogue
end Schinzel.Arch
