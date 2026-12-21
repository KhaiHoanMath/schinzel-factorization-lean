module

public import Schinzel.Normal

@[expose] public section

/-!
# Lifting a block of terms to a lower-dimensional torus

An integral rectangular matrix maps exponents into a lattice in the
ambient exponent group. A block whose exponent differences lie in this
lattice is a translate of a pullback. If the map is injective, units
are reflected as well.
-/

noncomputable section
namespace Schinzel
open Matrix AddMonoidAlgebra
open scoped Matrix

variable {r n : ℕ} {K : Type*} [Field K]

/-- Pullback along the monomial map defined by a rectangular matrix. -/
def chartPull (W : Matrix (Fin r) (Fin n) ℤ) : Laurent K r →+* Laurent K n :=
  mapDomainRingHom K W.vecMulLinear.toAddMonoidHom

@[simp] theorem chartPull_single (W : Matrix (Fin r) (Fin n) ℤ) (v : Vec r) (c : K) :
    chartPull W (single v c) = single (v ᵥ* W) c := mapDomain_single

theorem chartPull_isUnit_iff (W : Matrix (Fin r) (Fin n) ℤ)
    (hw : Function.Injective W.vecMulLinear.toAddMonoidHom) (H : Laurent K r) :
    IsUnit (chartPull W H) ↔ IsUnit H := by
  refine ⟨?_, fun hu => hu.map _⟩
  intro hu
  obtain ⟨w, c, hc, he⟩ := unit_single hu
  have hm : w ∈ (chartPull W H).coeff.support := by
    rw [he, coeff_single, Finsupp.support_single _ hc]
    exact Finset.mem_singleton_self _
  change w ∈ (H.coeff.mapDomain W.vecMulLinear.toAddMonoidHom).support at hm
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
  have hinj : Function.Injective (chartPull W : Laurent K r →+* Laurent K n) :=
    mapDomain_injective hw
  have hH : H = single v c := by
    apply hinj
    rw [chartPull_single, he]
    change v ᵥ* W = w at hv
    rw [hv]
  rw [hH]
  exact monomial_unit _ hc

theorem spec_chartPull (W : Matrix (Fin r) (Fin n) ℤ) (a : Vec n) (H : Laurent K r) :
    spec a (chartPull W H) = spec (W *ᵥ a) H := by
  induction H using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single v c => simp only [chartPull_single, spec_single, dotProduct_mulVec]

/-- Translate by any exponent of the block and lift the resulting
differences. Neither injectivity nor saturation is needed here. -/
theorem chart_lift (W : Matrix (Fin r) (Fin n) ℤ) (s : Finset (Vec n)) (c : Vec n → K)
    (h : ∀ v ∈ s, ∀ w ∈ s, ∃ u : Vec r, u ᵥ* W = w - v) :
    ∃ (H : Laurent K r) (U : Laurent K n), IsUnit U ∧
      (∑ i ∈ s, single i (c i)) = U * chartPull W H := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact ⟨0, 1, isUnit_one, by simp⟩
  choose! u hu using h v hv
  refine ⟨∑ i ∈ s, single (u i) (c i), single v 1, monomial_unit v one_ne_zero, ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [chartPull_single, single_mul_single, hu i hi, add_sub_cancel, one_mul]

end Schinzel
