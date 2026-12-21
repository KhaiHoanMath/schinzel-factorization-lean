module

public import Schinzel.ScalarCore
public import Schinzel.GeometricComplement
public import Schinzel.OrbitRank
public import Schinzel.OrbitPull
public import Schinzel.CoefficientField
public import Schinzel.NormCriterion

@[expose] public section

/-!
# Descending irreducibility from one geometric component

Every nonunit divisor of the ground-field core must acquire the same
irreducible divisor after extending scalars. Separation rules out a
second copy of that divisor.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra LaurentPolynomial

variable {K : Type*} [Field K] {n : ℕ} {J : Laurent K n}
  {s : Finset (Laurent (AlgebraicClosure K) n)} {G : Laurent (AlgebraicClosure K) n}
  {L : IntermediateField K (AlgebraicClosure K)} {g : Laurent L n} {a : Vec n}

theorem root_on_component
    (ha : Associated (geometric J) (∏ H ∈ s, H))
    (ht : ∀ H ∈ s, ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      conjugation σ G = H)
    (hg : mapRingHom (Vec n) (algebraMap L (AlgebraicClosure K)) g = G)
    {x : (AlgebraicClosure K)ˣ} (hx : eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a J) = 0) :
    ∃ φ : L →+* AlgebraicClosure K, φ.comp (algebraMap K L) = algebraMap K (AlgebraicClosure K) ∧
      eval₂ φ x (spec a g) = 0 := by
  let ψ := eval₂ (RingHom.id (AlgebraicClosure K)) x
  have hz : ψ (spec a (geometric J)) = 0 := by
    unfold geometric ψ
    rwa [← map_spec_coeff, eval₂_mapRingHom, RingHom.id_comp]
  have h := ((ha.map (spec a)).map ψ).eq_zero_iff.mp hz
  rw [map_prod, map_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨H, hH, hzero⟩ := h
  obtain ⟨σ, rfl⟩ := ht H hH
  let φ := σ.toRingEquiv.toRingHom.comp (algebraMap L (AlgebraicClosure K))
  refine ⟨φ, RingHom.ext fun r => σ.commutes r, ?_⟩
  have he : conjugation σ G = mapRingHom (Vec n) φ g := by
    ext v
    rw [← hg, conjugation_coeff, coeff_mapRingHom, coeff_mapRingHom]
    rfl
  rw [he, ← map_spec_coeff] at hzero
  unfold ψ at hzero
  rwa [eval₂_mapRingHom, RingHom.id_comp] at hzero

theorem component_core_dvd
    (ha : Associated (geometric J) (∏ H ∈ s, H))
    (ht : ∀ H ∈ s, ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      conjugation σ G = H)
    (hg : mapRingHom (Vec n) (algebraMap L (AlgebraicClosure K)) g = G)
    (hJ : spec a J ≠ 0) (hgs : spec a g ≠ 0) (hi : Irreducible (core (spec a g)))
    {A : LaurentPolynomial K} (hu : ¬IsUnit A) (hd : A ∣ core (spec a J)) :
    core (spec a g) ∣ mapRingHom ℤ (algebraMap K L) A := by
  let _ := laurent_pid L
  obtain ⟨x,hx⟩ := exists_laurent_zero hu
  obtain ⟨hzero,hnt⟩ := ((isCore_core hJ).eval₂_eq_zero_iff x).mp (eval₂_zero_of_dvd hd hx)
  obtain ⟨φ,he,hφ⟩ := root_on_component ha ht hg hzero
  obtain ⟨D,hD,hDt⟩ := (isCore_core hgs).split
  have hgc := eval₂_zero_of_dvd hD.dvd hφ
  rw [map_mul, mul_eq_zero] at hgc
  have hc := hgc.resolve_right (fun h => hnt (hDt.root h))
  refine (hi.isCoprime_or_dvd _).resolve_left ?_
  intro h
  have hp := (h.map (eval₂ φ x)).ne_zero_or_ne_zero
  rw [eval₂_mapRingHom, he] at hp
  exact hp.elim (fun h => h hc) (fun h => h hx)

/-- Two nonunit factors would both contain the chosen core over L.
After cancellation the second copy would have to come from R. -/
theorem irreducible_of_component
    (ha : Associated (geometric J) (∏ H ∈ s, H))
    (ht : ∀ H ∈ s, ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      conjugation σ G = H)
    (hg : mapRingHom (Vec n) (algebraMap L (AlgebraicClosure K)) g = G)
    {R : Laurent L n} (hR : mapRingHom (Vec n) (algebraMap K L) J = g * R)
    (hJ : spec a J ≠ 0) (hu : ¬ IsUnit (core (spec a J))) (hgs : spec a g ≠ 0)
    (hsep : ¬core (spec a g) ∣ spec a R)
    (hi : Irreducible (core (spec a g))) : Irreducible (core (spec a J)) := by
  refine ⟨hu, ?_⟩
  intro A B he
  by_contra! h
  have hA := component_core_dvd ha ht hg hJ hgs hi h.1 ⟨B, he⟩
  have hB := component_core_dvd ha ht hg hJ hgs hi h.2 ⟨A, he.trans (mul_comm _ _)⟩
  have hh := mul_dvd_mul hA hB
  rw [← map_mul, ← he] at hh
  have hd := hh.trans (map_dvd (mapRingHom ℤ (algebraMap K L)) (isCore_core hJ).dvd)
  rw [map_spec_coeff, hR, map_mul] at hd
  obtain ⟨D, hD, htD⟩ := (isCore_core hgs).split
  have hh' := hd.trans (mul_dvd_mul hD.dvd (dvd_refl (spec a R)))
  rw [mul_assoc] at hh'
  exact hsep (((isCore_core hgs).free.coprime htD).dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left hi.ne_zero).mp hh'))

end Schinzel
