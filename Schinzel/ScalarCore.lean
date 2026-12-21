module

public import Schinzel.Torsion
public import Schinzel.ScalarLaurent

@[expose] public section

/-!
# Scalar extension and removal of torsion

A linear retraction of the coefficient embedding induces an additive
retraction on Laurent rings. It commutes with multiplication by each
polynomial over the smaller field, so quotients and Bézout identities
descend. The torsion factors are detected by binomials fixed by every
coefficient embedding.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra

variable {K L : Type*} [Field K] [Field L] (φ : K →+* L) {G : Type*} [AddCommGroup G]

theorem map_spec_coeff {n : ℕ} (a : Vec n) (F : Laurent K n) :
    mapRingHom ℤ φ (spec a F) = spec a (mapRingHom (Vec n) φ F) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom φ (line a)) F

theorem map_coeff_dvd_iff (P Q : AddMonoidAlgebra K G) :
    mapRingHom G φ P ∣ mapRingHom G φ Q ↔ P ∣ Q :=
  map_groupAlgebra_dvd_iff φ P Q

theorem map_coeff_isUnit_iff (P : AddMonoidAlgebra K G) :
    IsUnit (mapRingHom G φ P) ↔ IsUnit P :=
  map_groupAlgebra_isUnit_iff φ P

theorem map_coeff_isCoprime_iff (P Q : AddMonoidAlgebra K G) :
    IsCoprime (mapRingHom G φ P) (mapRingHom G φ Q) ↔ IsCoprime P Q := by
  refine ⟨?_, fun h => h.map _⟩
  obtain ⟨π, hπ, hmul⟩ := groupAlgebra_retraction φ G
  rintro ⟨A, B, h⟩
  have h' := congrArg π (h.trans (map_one (mapRingHom G φ)).symm)
  rw [map_add, mul_comm A, mul_comm B, hmul, hmul, hπ] at h'
  exact ⟨π A, π B, by rwa [mul_comm, mul_comm (π B)]⟩

theorem map_coeff_associated_iff (P Q : LaurentPolynomial K) :
    Associated (mapRingHom ℤ φ P) (mapRingHom ℤ φ Q) ↔ Associated P Q := by
  simp only [dvd_dvd_iff_associated.symm, map_coeff_dvd_iff]

theorem map_coeff_binom (j : ℕ) :
    mapRingHom ℤ φ (binom j) = binom j := by
  rw [binom, binom, map_sub, map_one]
  congr 1
  change mapRingHom ℤ φ (single _ 1) = single _ 1
  rw [mapRingHom_single, map_one]

theorem map_coeff_torsionOnly_iff (P : LaurentPolynomial K) :
    TorsionOnly (mapRingHom ℤ φ P) ↔ TorsionOnly P := by
  unfold TorsionOnly
  refine exists_congr fun l => ?_
  simpa only [map_list_prod, List.map_map, Function.comp_def, map_coeff_binom] using
    map_coeff_dvd_iff φ P (l.map binom).prod

theorem map_coeff_free_iff (P : LaurentPolynomial K) :
    TorsionFreePart (mapRingHom ℤ φ P) ↔ TorsionFreePart P := by
  unfold TorsionFreePart
  refine forall_congr' fun j => ?_
  simpa only [map_coeff_binom] using map_coeff_isCoprime_iff φ P (binom j)

theorem map_isCore {P C : LaurentPolynomial K} (h : IsCore P C) :
    IsCore (mapRingHom ℤ φ P) (mapRingHom ℤ φ C) := by
  obtain ⟨D, hd, ht⟩ := h.split
  refine ⟨(map_coeff_free_iff φ C).mpr h.free, mapRingHom ℤ φ D, ?_,
    (map_coeff_torsionOnly_iff φ D).mpr ht⟩
  rw [← map_mul]
  exact hd.map _

theorem map_core_associated (P : LaurentPolynomial K) :
    Associated (mapRingHom ℤ φ (core P)) (core (mapRingHom ℤ φ P)) := by
  by_cases h : P = 0
  · simp [h, core]
  have hn : mapRingHom ℤ φ P ≠ 0 := by
    obtain ⟨π, hπ, -⟩ := groupAlgebra_retraction φ ℤ
    intro he
    exact h ((hπ P).symm.trans ((congrArg π he).trans (map_zero π)))
  exact (map_isCore φ (isCore_core h)).unique (isCore_core hn)

end Schinzel
