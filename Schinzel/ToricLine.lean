module

public import Schinzel.ToricNormalization

@[expose] public section

/-!
# Function fields of the base torus and of a line

Two changes of coefficients occur in the reduction to the monic
Bertini theorem. The first is a power substitution followed by
passage to the fraction field. The second restricts to a line
with sufficiently large relations.
-/

noncomputable section
namespace Schinzel.Toric

open Polynomial AddMonoidAlgebra Matrix

variable {K : Type*} [Field K] {s D : ℕ}

def powerField (K : Type*) [Field K] (s h : ℕ) :
    Laurent K s →+* FractionRing (Laurent K s) :=
  (algebraMap _ _).comp (pull (scale s h))

def lineMatrix (r : Vec s) : Rect s 1 := Matrix.of fun i _ => r i

def lineField (r : Vec s) : Laurent K s →+* FractionRing K[X] :=
  innerFraction.comp (chartPull (lineMatrix r))

theorem innerFraction_injective : Function.Injective (innerFraction (K := K)) := by
  intro u v h
  rw [innerFraction, RingHom.comp_apply, RingHom.comp_apply] at h
  apply RankOne.collapse.injective
  refine (IsLocalization.lift_injective_iff _).mpr ?_ h
  intro x y
  simp only [LaurentPolynomial.algebraMap_eq_toLaurent, toLaurent_injective.eq_iff,
    (IsFractionRing.injective _ _).eq_iff]

theorem lineField_nonzero {P : Laurent K s} {r : Vec s}
    (hp : P ≠ 0) (hw : P ∈ window K s D) (hr : NoShortRelation (2*D) r) :
    lineField r P ≠ 0 := by
  rw [lineField,RingHom.comp_apply,map_ne_zero_iff _ innerFraction_injective]
  have h (Q : Laurent K s) :
      RankOne.collapse (chartPull (lineMatrix r) Q) = spec r Q := by
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
    | single v x =>
      rw [chartPull_single,RankOne.collapse,mapDomainRingEquiv_single,spec_single]
      rfl
  intro he
  apply spec_ne_zero hp (a := r) _ ((h P).symm.trans (by rw [he,map_zero]))
  intro v hv hn
  apply hr _ hn
  obtain ⟨u,hu,hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨w,hw',rfl⟩ := Finset.mem_image.mp hv
  intro i
  have := mem_window.mp hw u hu i
  have := mem_window.mp hw w hw' i
  rw [Pi.sub_apply]
  omega

private theorem unit_of_unit_toLaurent {R : Type*} [CommRing R] [IsDomain R]
    {g : R[X]} (h0 : g.coeff 0 ≠ 0) (hu : IsUnit (toLaurent g)) : IsUnit g := by
  let φ := IsLocalization.toLocalizationMap (.powers (X : R[X])) (LaurentPolynomial R)
  have hd : toLaurent g ∣ toLaurent 1 := hu.dvd
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (φ.map_dvd_map (m₁ := g) (m₂ := 1)).mp hd
  rw [mul_one] at hn
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow prime_X n).mp hn
  cases i with
  | zero => rw [pow_zero] at hi; exact associated_one_iff_isUnit.mp hi
  | succ i =>
    exact (h0 (X_dvd_iff.mp ((dvd_pow_self _ (Nat.succ_ne_zero i)).trans hi.symm.dvd))).elim

theorem field_irreducible {p : Polynomial (Laurent K s)}
    (hi : Irreducible p.toLaurent) (h0 : p.coeff 0 ≠ 0) (hd : 0 < p.natDegree) :
    Irreducible (p.map (algebraMap _ (FractionRing (Laurent K s)))) := by
  let _ := laurent_ufd K s
  let _ : NormalizedGCDMonoid (Laurent K s) := Classical.choice inferInstance
  have hir : Irreducible p := by
    refine ⟨not_isUnit_of_natDegree_pos _ hd,?_⟩
    rintro g f rfl
    rw [mul_coeff_zero] at h0
    exact (hi.isUnit_or_isUnit (map_mul toLaurent _ _)).imp
      (unit_of_unit_toLaurent (left_ne_zero_of_mul h0))
      (unit_of_unit_toLaurent (right_ne_zero_of_mul h0))
  exact (hir.isPrimitive hd.ne').irreducible_iff_irreducible_map_fraction_map.mp hir

end Schinzel.Toric
