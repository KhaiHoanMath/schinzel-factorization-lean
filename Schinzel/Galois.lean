module

public import Schinzel.TheoremA
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

/-!
# Coefficient descent for Laurent polynomials

Conjugation fixes the exponent lattice. Consequently it commutes with
pullback by every integral matrix, including a singular one. In characteristic
zero the invariant Laurent polynomials are precisely the polynomials over
the ground field. This follows by applying the infinite Galois fixed-field
theorem to each coefficient, while retaining the finite support.
-/

noncomputable section
namespace Schinzel

open AddMonoidAlgebra
variable {K : Type*} [Field K] {n : ℕ}

/-- The action of an automorphism of the algebraic closure on coefficients. -/
def conjugation (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    Laurent (AlgebraicClosure K) n ≃+* Laurent (AlgebraicClosure K) n :=
  mapRingEquiv (Vec n) σ.toRingEquiv

@[simp] theorem conjugation_coeff (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (P : Laurent (AlgebraicClosure K) n) (v : Vec n) :
    (conjugation σ P).coeff v = σ (P.coeff v) :=
  coeff_mapRingEquiv σ.toRingEquiv P v

@[simp] theorem geometric_coeff (P : Laurent K n) (v : Vec n) :
    (geometric P).coeff v = algebraMap K (AlgebraicClosure K) (P.coeff v) :=
  coeff_mapRingHom _ _ _

@[simp] theorem conjugation_geometric (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (P : Laurent K n) : conjugation σ (geometric P) = geometric P := by
  ext v
  rw [conjugation_coeff, geometric_coeff, σ.commutes]

theorem geometric_injective : Function.Injective (geometric (K := K) (n := n)) := by
  intro P Q h
  ext v
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [← geometric_coeff, ← geometric_coeff, h]

theorem geometric_pull (U : Mat n) (P : Laurent K n) :
    geometric (pull U P) = pull U (geometric P) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom
    (algebraMap K (AlgebraicClosure K)) U.vecMulLinear.toAddMonoidHom) P

theorem conjugation_pull (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (U : Mat n) (P : Laurent (AlgebraicClosure K) n) :
    conjugation σ (pull U P) = pull U (conjugation σ P) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom
    σ.toRingEquiv.toRingHom U.vecMulLinear.toAddMonoidHom) P

@[simp] theorem support_conjugation (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (P : Laurent (AlgebraicClosure K) n) :
    (conjugation σ P).coeff.support = P.coeff.support := by
  ext v
  simp

/-- Descent does not require a common finite normal extension to be chosen. -/
theorem geometric_of_invariant [CharZero K] {P : Laurent (AlgebraicClosure K) n}
    (h : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, conjugation σ P = P) :
    ∃ Q : Laurent K n, geometric Q = P := by
  classical
  have hc (v : Vec n) : ∃ c : K, algebraMap K (AlgebraicClosure K) c = P.coeff v := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (P.coeff v)).mpr
    intro σ
    rw [← conjugation_coeff, h]
  choose c hc using hc
  have hs (v : Vec n) (hv : c v ≠ 0) : v ∈ P.coeff.support := by
    rw [Finsupp.mem_support_iff, ← hc]
    simpa using hv
  refine ⟨ofCoeff (Finsupp.onFinset P.coeff.support c hs), ?_⟩
  ext v
  rw [geometric_coeff]
  exact hc v

/-- The deck transformation parameter of a power cover. -/
theorem root_of_order [CharZero K] {m : ℕ} (hm : m ≠ 0) :
    ∃ ζ : (AlgebraicClosure K)ˣ, orderOf ζ = m := by
  let : NeZero m := ⟨hm⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) m
  exact ⟨(hz.isUnit hm).unit, (hz.isUnit_unit hm).eq_orderOf.symm⟩

@[simp] theorem geometric_zero : geometric (0 : Laurent K n) = 0 :=
  map_zero (mapRingHom (Vec n) (algebraMap K (AlgebraicClosure K)))

@[simp] theorem geometric_one : geometric (1 : Laurent K n) = 1 :=
  map_one (mapRingHom (Vec n) (algebraMap K (AlgebraicClosure K)))

@[simp] theorem geometric_eq_zero_iff (P : Laurent K n) : geometric P = 0 ↔ P = 0 :=
  ⟨fun h => geometric_injective (h.trans geometric_zero.symm), by rintro rfl; exact geometric_zero⟩

@[simp] theorem geometric_mul (P Q : Laurent K n) :
    geometric (P*Q) = geometric P * geometric Q :=
  map_mul (mapRingHom (Vec n) (algebraMap K (AlgebraicClosure K))) P Q

theorem geometric_prod {ι : Type*} (s : Finset ι) (P : ι → Laurent K n) :
    geometric (∏ i ∈ s, P i) = ∏ i ∈ s, geometric (P i) :=
  map_prod (mapRingHom (Vec n) (algebraMap K (AlgebraicClosure K))) P s

/-- The quotient of two rational polynomials is itself rational whenever
it is a Laurent polynomial over the algebraic closure. -/
theorem geometric_dvd_geometric_iff [CharZero K] (P Q : Laurent K n) :
    geometric P ∣ geometric Q ↔ P ∣ Q := by
  constructor
  · by_cases hp : P = 0
    · simp [hp]
    have hn : geometric P ≠ 0 := (geometric_eq_zero_iff P).not.mpr hp
    rintro ⟨D, hD⟩
    have hinv (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : conjugation σ D = D := by
      apply mul_left_cancel₀ hn
      have h := congrArg (conjugation σ) hD
      rw [conjugation_geometric, map_mul, conjugation_geometric] at h
      exact h.symm.trans hD
    obtain ⟨E, rfl⟩ := geometric_of_invariant hinv
    exact ⟨E, geometric_injective (hD.trans (geometric_mul _ _).symm)⟩
  · rintro ⟨D, rfl⟩
    exact ⟨geometric D, geometric_mul P D⟩

theorem isUnit_geometric_iff [CharZero K] (P : Laurent K n) :
    IsUnit (geometric P) ↔ IsUnit P := by
  simpa only [geometric_one, isUnit_iff_dvd_one] using geometric_dvd_geometric_iff P 1

theorem geometric_associated_iff [CharZero K] (P Q : Laurent K n) :
    Associated (geometric P) (geometric Q) ↔ Associated P Q := by
  simp only [dvd_dvd_iff_associated.symm, geometric_dvd_geometric_iff]

end Schinzel
