module

public import Schinzel.Extend
public import Schinzel.OneVariable
public import Schinzel.TowerLocalization

@[expose] public section

/-!
# Elimination for Laurent polynomials

Over a domain, adjoining fractions of the coefficients turns a Laurent
polynomial ring in one variable into a principal ideal domain. A Bézout
identity there descends, after clearing the denominators, to a nonzero
element of the coefficient ring in the ideal of the two equations.
-/

noncomputable section
namespace Schinzel
open LaurentPolynomial

namespace Elimination
variable {R : Type*} [CommRing R] [IsDomain R]

open scoped AlgebraMonoidAlgebra

/-- A prime not dividing the second equation becomes either a unit or a
prime still not dividing the second equation. In either case the two
equations are coprime over the fraction field. -/
theorem coprime_after_localization {F G : LaurentPolynomial R} (hf : Prime F)
    (hfg : ¬ F ∣ G) : IsCoprime (liftCoeffs F) (liftCoeffs G) := by
  let _ := laurent_pid (FractionRing R)
  let _ := localization (R := R)
  let ψ := IsLocalization.toLocalizationMap
    ((nonZeroDivisors R).map (C : R →+* LaurentPolynomial R))
    (LaurentPolynomial (FractionRing R))
  by_cases h : IsUnit (liftCoeffs F)
  · exact (isCoprime_zero_right.mpr h).of_isCoprime_of_dvd_right (dvd_zero _)
  have hp : Prime (liftCoeffs F) :=
    ψ.map_prime hf ((map_ne_zero_iff _ liftCoeffs_injective).mpr hf.ne_zero) h
  apply (hp.irreducible.isCoprime_or_dvd _).resolve_right
  intro hd
  obtain ⟨_, ⟨c, hcn, rfl⟩, hdiv⟩ := (ψ.map_dvd_map (m₁ := F) (m₂ := G)).mp hd
  have hdc := (hf.dvd_or_dvd hdiv).resolve_right hfg
  exact h (isUnit_of_dvd_unit (map_dvd liftCoeffs hdc)
    (liftCoeffs_unit (nonZeroDivisors.ne_zero hcn)))

/-- Clear the denominators in a Bézout identity over the fraction field. -/
theorem descend_bezout {L : Type*} [Field L]
    (φ : LaurentPolynomial R →+* LaurentPolynomial L)
    (hi : Function.Injective φ)
    (hc : ∀ P : LaurentPolynomial L, ∃ c : R, c ≠ 0 ∧
      ∃ F : LaurentPolynomial R, P * φ (C c) = φ F)
    {F G : LaurentPolynomial R} (h : IsCoprime (φ F) (φ G)) :
    ∃ c : R, c ≠ 0 ∧ ∃ f g : LaurentPolynomial R, f * F + g * G = C c := by
  obtain ⟨u, v, he⟩ := h
  obtain ⟨c, hcn, f, hf⟩ := hc u
  obtain ⟨d, hdn, g, hg⟩ := hc v
  refine ⟨c * d, mul_ne_zero hcn hdn, f * C d, g * C c, hi ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, map_mul, ← hf, ← hg, map_mul C, map_mul]
  calc
    _ = (u * φ F + v * φ G) * (φ (C c) * φ (C d)) := by ring
    _ = _ := by rw [he, one_mul]

/-- One-variable Laurent elimination over an arbitrary integral domain. -/
theorem eliminate {F G : LaurentPolynomial R} (hf : Prime F) (hfg : ¬ F ∣ G) :
    ∃ c : R, c ≠ 0 ∧ ∃ f g : LaurentPolynomial R, f * F + g * G = C c := by
  exact descend_bezout (R := R) (L := FractionRing R) liftCoeffs liftCoeffs_injective
    clearCoeffs (coprime_after_localization hf hfg)

end Elimination

variable {K : Type*} [Field K]

/-- Eliminate the first variable of a pair of nonassociated irreducible
Laurent polynomials. The other variables form the coefficient ring. -/
theorem eliminate_first {n : ℕ} {F G : Laurent K (n+1)}
    (hf : Irreducible F) (hg : Irreducible G) (hfg : ¬ Associated F G) :
    ∃ A : Laurent K n, A ≠ 0 ∧ ∃ f g : Laurent K (n+1),
      f * F + g * G = extend A := by
  let _ := laurent_ufd K (n+1)
  have hp := (MulEquiv.prime_iff laurentTower).mpr hf.prime
  have hn : ¬ laurentTower F ∣ laurentTower G := by
    intro h
    have hd := map_dvd laurentTower.symm h
    rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at hd
    exact hfg (dvd_dvd_iff_associated.mp ⟨hd, hf.dvd_symm hg hd⟩)
  obtain ⟨A, ha, f, g, he⟩ := Elimination.eliminate hp hn
  refine ⟨A, ha, laurentTower.symm f, laurentTower.symm g, laurentTower.injective ?_⟩
  rw [map_add, map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
    laurentTower_extend, he]

/-- A planar pair admits a nonzero univariate eliminant in the second
coordinate, with explicit Laurent Bézout coefficients. -/
theorem plane_elimination {F G : Laurent K 2}
    (hf : Irreducible F) (hg : Irreducible G) (hfg : ¬ Associated F G) :
    ∃ A : LaurentPolynomial K, A ≠ 0 ∧ ∃ f g : Laurent K 2,
      f * F + g * G = extend (n := 1) (RankOne.collapse.symm A) := by
  obtain ⟨A, ha, f, g, he⟩ := eliminate_first (n := 1) hf hg hfg
  refine ⟨RankOne.collapse A, (map_ne_zero_iff _ RankOne.collapse.injective).mpr ha, f, g, ?_⟩
  rwa [RingEquiv.symm_apply_apply]

end Schinzel
