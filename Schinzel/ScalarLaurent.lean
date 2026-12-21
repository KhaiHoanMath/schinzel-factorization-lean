module

public import Schinzel.Laurent
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Divisibility after extending the coefficient field

A linear retraction of the coefficient embedding induces a projection
of the group algebra. It need not preserve products, but commutes with
multiplication by polynomials over the original field. Applying it to a
quotient gives a quotient over the original field.
-/

noncomputable section

namespace Schinzel
open AddMonoidAlgebra
variable {K L : Type*} [Field K] [Field L] {G : Type*} [AddCommGroup G] {n : ℕ}

private theorem project_coeff_mul [Algebra K L] (π : L →ₗ[K] K)
    (P : AddMonoidAlgebra K G) (D : AddMonoidAlgebra L G) :
    AddMonoidAlgebra.map π.toAddMonoidHom (mapRingHom G (algebraMap K L) P * D) =
      P * AddMonoidAlgebra.map π.toAddMonoidHom D := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, zero_mul, AddMonoidAlgebra.map_zero, zero_mul]
  | add _ _ h₁ h₂ =>
    rw [map_add, add_mul, AddMonoidAlgebra.map_add, h₁, h₂, add_mul]
  | single v r =>
    ext w
    rw [mapRingHom_single, coeff_map, Finsupp.mapRange_apply, coeff_single_mul_apply,
      coeff_single_mul_apply, coeff_map, Finsupp.mapRange_apply, ← Algebra.smul_def]
    exact π.map_smul r _

/-- A projection onto the original group algebra, linear over that algebra. -/
theorem groupAlgebra_retraction (φ : K →+* L) (G : Type*) [AddCommGroup G] :
    ∃ π : AddMonoidAlgebra L G →+ AddMonoidAlgebra K G,
      (∀ P, π (mapRingHom G φ P) = P) ∧
      (∀ P D, π (mapRingHom G φ P * D) = P * π D) := by
  let _ : Algebra K L := φ.toAlgebra
  obtain ⟨r, hr⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  let π : AddMonoidAlgebra L G →+ AddMonoidAlgebra K G :=
    ⟨⟨AddMonoidAlgebra.map r.toAddMonoidHom, AddMonoidAlgebra.map_zero _⟩,
      AddMonoidAlgebra.map_add _⟩
  refine ⟨π, ?_, project_coeff_mul r⟩
  intro P
  change AddMonoidAlgebra.map r.toAddMonoidHom (mapRingHom G φ P) = P
  ext v
  rw [coeff_map, Finsupp.mapRange_apply, coeff_mapRingHom]
  change r (algebraMap K L (P.coeff v)) = P.coeff v
  rw [← mul_one (algebraMap K L _), ← Algebra.smul_def, map_smul, hr, smul_eq_mul, mul_one]

/-- Scalar extension reflects divisibility in an additive group algebra. -/
theorem map_groupAlgebra_dvd_iff (φ : K →+* L) (P Q : AddMonoidAlgebra K G) :
    mapRingHom G φ P ∣ mapRingHom G φ Q ↔ P ∣ Q := by
  refine ⟨?_, _root_.map_dvd (mapRingHom G φ)⟩
  obtain ⟨π, hπ, hmul⟩ := groupAlgebra_retraction φ G
  rintro ⟨D, hd⟩
  exact ⟨π D, (hπ Q).symm.trans ((congrArg π hd).trans (hmul P D))⟩

theorem map_groupAlgebra_isUnit_iff (φ : K →+* L) (P : AddMonoidAlgebra K G) :
    IsUnit (mapRingHom G φ P) ↔ IsUnit P := by
  simpa only [map_one, isUnit_iff_dvd_one] using map_groupAlgebra_dvd_iff φ P 1

theorem map_laurent_dvd_iff (φ : K →+* L) (P Q : Laurent K n) :
    mapRingHom (Vec n) φ P ∣ mapRingHom (Vec n) φ Q ↔ P ∣ Q :=
  map_groupAlgebra_dvd_iff φ P Q

theorem map_laurent_isUnit_iff (φ : K →+* L) (P : Laurent K n) :
    IsUnit (mapRingHom (Vec n) φ P) ↔ IsUnit P :=
  map_groupAlgebra_isUnit_iff φ P

theorem map_laurent_associated_iff (φ : K →+* L) (P Q : Laurent K n) :
    Associated (mapRingHom (Vec n) φ P) (mapRingHom (Vec n) φ Q) ↔ Associated P Q := by
  simp only [dvd_dvd_iff_associated.symm, map_laurent_dvd_iff]

end Schinzel
