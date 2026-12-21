module

public import Schinzel.NormDisjoint
public import Schinzel.ScalarCore

@[expose] public section

/-!
# Irreducibility of an absolute norm

Choose a rational irreducible divisor of the norm containing the given
factor after extension of scalars. Taking norms again shows that the
original norm divides a power of this divisor. Thus multiplicity one of
the given factor forces irreducibility of its norm over the rationals.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {F : Laurent K n}

attribute [local instance] laurent_ufd

/-- Every embedding gives the same factor when the coefficients are rational. -/
theorem rationalNorm_map_rat (K : Type*) [Field K] [NumberField K] (D : Laurent ℚ n) :
    rationalNorm (mapRingHom (Vec n) (algebraMap ℚ K) D) = D ^ Module.finrank ℚ K := by
  apply laurent_map_injective (algebraMap ℚ (AlgebraicClosure K))
  rw [rationalNorm_spec, map_pow]
  have he (σ : K →ₐ[ℚ] AlgebraicClosure K) :
      mapRingHom (Vec n) σ.toRingHom (mapRingHom (Vec n) (algebraMap ℚ K) D) =
        mapRingHom (Vec n) (algebraMap ℚ (AlgebraicClosure K)) D := by
    ext v
    rw [coeff_mapRingHom, coeff_mapRingHom, coeff_mapRingHom]
    exact σ.commutes _
  simp only [he, Finset.prod_const, Finset.card_univ, AlgHom.card]

private theorem exists_rational_factor (hi : Irreducible F) {P : Laurent ℚ n}
    (hn : P ≠ 0) (hd : F ∣ mapRingHom (Vec n) (algebraMap ℚ K) P) :
    ∃ D : Laurent ℚ n, Irreducible D ∧ D ∣ P ∧
      F ∣ mapRingHom (Vec n) (algebraMap ℚ K) D := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hn rfl).elim
  | unit u hu => exact (hi.not_isUnit (isUnit_of_dvd_unit hd (hu.map _))).elim
  | mul A D hA hD ih =>
    rw [map_mul] at hd
    rcases hi.prime.dvd_or_dvd hd with h|h
    · exact ⟨D, hD, dvd_mul_right .., h⟩
    · obtain ⟨Q, hQ, hdQ, hFQ⟩ := ih hA h
      exact ⟨Q, hQ, hdQ.trans (dvd_mul_left ..), hFQ⟩

/-- If an irreducible factor occurs simply in its rational norm after
extending scalars back to the number field, the norm is irreducible. -/
theorem irreducible_rationalNorm (hi : Irreducible F)
    (hs : ¬ F ^ 2 ∣ mapRingHom (Vec n) (algebraMap ℚ K) (rationalNorm F)) :
    Irreducible (rationalNorm F) := by
  have hn := rationalNorm_ne_zero hi.ne_zero
  obtain ⟨D, hD, ⟨Q, hQ⟩, hFD⟩ := exists_rational_factor hi hn (dvd_rationalNorm F)
  have hp : rationalNorm F ∣ D ^ Module.finrank ℚ K := by
    rw [← rationalNorm_map_rat]
    obtain ⟨A, hA⟩ := hFD
    rw [hA, rationalNorm_mul]
    exact dvd_mul_right ..
  have hunit : IsUnit Q := by
    by_contra h
    rw [hQ] at hn hp
    obtain ⟨R, hR, hRQ⟩ := WfDvdMonoid.exists_irreducible_factor h (right_ne_zero_of_mul hn)
    have hRD : R ∣ D := hR.prime.dvd_of_dvd_pow ((hRQ.trans (dvd_mul_left ..)).trans hp)
    have hDQ : D ∣ Q := (hR.dvd_symm hD hRD).trans hRQ
    apply hs
    rw [hQ, map_mul, sq]
    exact mul_dvd_mul hFD (hFD.trans (map_dvd _ hDQ))
  rw [hQ]
  exact (associated_mul_unit_right D Q hunit).irreducible hD

end Schinzel
