module

public import Schinzel.Lattice
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

@[expose] public section

/-!
# Laurent polynomials and the exceptional hyperplanes

An exponent is a row vector in ℤⁿ. The matrix U acts on the right on exponents
and on the left on directions. For nonsingular U, pullback reflects divisibility
by extraction of the coefficients belonging to the image lattice.
-/

noncomputable section
namespace Schinzel
open Matrix AddMonoidAlgebra
open scoped Matrix

abbrev Laurent (K : Type*) [Semiring K] (n : ℕ) := AddMonoidAlgebra K (Vec n)

variable {K : Type*} [Field K] {n : ℕ}

def line (a : Vec n) : Vec n →+ ℤ where
  toFun v := v ⬝ᵥ a
  map_zero' := zero_dotProduct _
  map_add' v w := add_dotProduct v w _

def spec (a : Vec n) : Laurent K n →+* LaurentPolynomial K :=
  mapDomainRingHom K (line a)

def pull (U : Mat n) : Laurent K n →+* Laurent K n :=
  mapDomainRingHom K U.vecMulLinear.toAddMonoidHom

@[simp] lemma spec_single (a v : Vec n) (r : K) :
    spec a (single v r) = single (v ⬝ᵥ a) r := mapDomain_single

@[simp] lemma pull_single (U : Mat n) (v : Vec n) (r : K) :
    pull U (single v r) = single (v ᵥ* U) r := mapDomain_single

lemma spec_pull (U : Mat n) (b : Vec n) (P : Laurent K n) :
    spec b (pull U P) = spec (U *ᵥ b) P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single v r => simp only [pull_single, spec_single, dotProduct_mulVec]

lemma pull_mul (U V : Mat n) (P : Laurent K n) :
    pull (U * V) P = pull V (pull U P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single v r => simp only [pull_single, vecMul_vecMul]

@[simp] lemma pull_one (P : Laurent K n) : pull (1 : Mat n) P = P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single v r => simp only [pull_single, vecMul_one]

theorem exponent_injective {U : Mat n} (hU : U.det ≠ 0) :
    Function.Injective U.vecMulLinear.toAddMonoidHom := by
  intro v w h
  apply smul_right_injective (Vec n) hU
  change v ᵥ* U = w ᵥ* U at h
  have h' := congrArg (fun x => x ᵥ* U.adjugate) h
  simpa only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one] using h'

lemma pull_injective {U : Mat n} (hU : U.det ≠ 0) :
    Function.Injective (pull U : Laurent K n →+* Laurent K n) :=
  mapDomain_injective (exponent_injective hU)

section Projection
variable {G : Type*} [AddCommGroup G] (f : G →+ G) (hf : Function.Injective f)

/-- Projection to the zero coset is linear over the image algebra. -/
theorem project_mul (P Q : AddMonoidAlgebra K G) :
    comapDomain f hf (mapDomain f P * Q) = P * comapDomain f hf Q := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [mapDomain_add, add_mul, comapDomain_add, h₁, h₂, add_mul]
  | single v r =>
    rw [mapDomain_single]
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [mul_add, comapDomain_add, h₁, h₂, comapDomain_add, mul_add]
    | single w s =>
      by_cases h : w ∈ Set.range f
      · obtain ⟨t,rfl⟩ := h
        rw [single_mul_single, ← map_add, comapDomain_single_map, comapDomain_single_map,
          single_mul_single]
      · have h' : f v + w ∉ Set.range f := by
          rintro ⟨t, ht⟩
          exact h ⟨t-v, by rw [map_sub, ht, add_sub_cancel_left]⟩
        rw [single_mul_single, comapDomain_single_of_notMem_range h' hf,
          comapDomain_single_of_notMem_range h hf, mul_zero]

theorem project_map (P : AddMonoidAlgebra K G) :
    comapDomain f hf (mapDomain f P) = P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [mapDomain_add, comapDomain_add, h₁, h₂]
  | single v r => rw [mapDomain_single, comapDomain_single_map]
end Projection

theorem pull_dvd_pull_iff {U : Mat n} (hU : U.det ≠ 0) (P Q : Laurent K n) :
    pull U P ∣ pull U Q ↔ P ∣ Q := by
  refine ⟨?_, map_dvd (pull U)⟩
  rintro ⟨D,hD⟩
  let f := U.vecMulLinear.toAddMonoidHom
  have hf := exponent_injective hU
  refine ⟨comapDomain f hf D, ?_⟩
  change mapDomain f Q = mapDomain f P * D at hD
  rw [← project_mul f hf, ← hD, project_map]

theorem isUnit_pull_iff {U : Mat n} (hU : U.det ≠ 0) (P : Laurent K n) :
    IsUnit (pull U P) ↔ IsUnit P := by
  simpa only [map_one, isUnit_iff_dvd_one] using pull_dvd_pull_iff hU P 1

def collisionSet (P : Laurent K n) : Finset (Vec n) :=
  P.coeff.support.biUnion fun v => P.coeff.support.image (fun w => v - w)

theorem support_separated (P : Laurent K n) {a : Vec n} (ha : Generic (collisionSet P) a) :
    Set.InjOn (line a) (P.coeff.support : Set (Vec n)) := by
  intro v hv w hw heq
  by_contra h
  apply ha (v-w) (Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩)
    (sub_ne_zero.mpr h)
  change v ⬝ᵥ a = w ⬝ᵥ a at heq
  rw [sub_dotProduct, heq, sub_self]

theorem spec_ne_zero {P : Laurent K n} (hP : P ≠ 0) {a : Vec n}
    (ha : Generic (collisionSet P) a) : spec a P ≠ 0 := by
  intro h
  apply hP
  apply coeff_injective
  apply Finsupp.mapDomain_injOn _ (support_separated P ha)
  · exact Set.Subset.rfl
  · simp
  · exact congrArg AddMonoidAlgebra.coeff h

end Schinzel
