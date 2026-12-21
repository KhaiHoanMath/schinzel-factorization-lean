module

public import Schinzel.GaloisLines
public import Schinzel.NormTransfer
public import Schinzel.ProjectiveField

@[expose] public section

/-!
# The coefficient field and extensions of constants

For an equation whose coefficient ratios generate its field, the
rational theorem suffices. To enlarge that field we must check whether
the specialized root fields acquire any of the new constants.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {n : ℕ} {F : Laurent K n}

omit [Algebra K L] in
theorem map_coeff_toLaurent (φ : K →+* L) (q : K[X]) :
    mapRingHom ℤ φ q.toLaurent = (q.map φ).toLaurent := by
  induction q using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial k c =>
    rw [map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      toLaurent_C_mul_X_pow, toLaurent_C_mul_X_pow, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, mapRingHom_single]

theorem core_base_change {a : Vec n} {f : K[X]}
    (ha : Associated (core (spec a F)) f.toLaurent) :
    Associated (core (spec a (mapRingHom (Vec n) (algebraMap K L) F)))
      (f.map (algebraMap K L)).toLaurent := by
  rw [← map_spec_coeff, ← map_coeff_toLaurent]
  exact (map_core_associated _ _).symm.trans (ha.map _)

theorem core_change_iff {a : Vec n} {f : K[X]}
    (hc : f.coeff 0 ≠ 0) (ha : Associated (core (spec a F)) f.toLaurent) :
    Irreducible (core (spec a (mapRingHom (Vec n) (algebraMap K L) F))) ↔
      Irreducible (f.map (algebraMap K L)) := by
  have h0 : (f.map (algebraMap K L)).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc
  rw [← RankOne.toLaurent_irreducible_iff h0]
  have he := core_base_change (L := L) ha
  exact ⟨he.irreducible, he.symm.irreducible⟩

theorem geometric_extension_iff (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (P : Laurent K n) :
    Irreducible (geometric (mapRingHom (Vec n) (algebraMap K L) P)) ↔
      Irreducible (geometric P) := by
  let _ := Algebra.IsAlgebraic.trans K L (AlgebraicClosure L)
  rw [irreducible_geometric_iff_map_closure (AlgebraicClosure L) P]
  have he : geometric (mapRingHom (Vec n) (algebraMap K L) P) =
      mapRingHom (Vec n) (algebraMap K (AlgebraicClosure L)) P := by
    ext v
    rw [geometric_coeff, coeff_mapRingHom, coeff_mapRingHom]
    rfl
  rw [he]

theorem stable_geometric_extension (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (P : Laurent K n) (a : Vec n) :
    StableAlong (geometric (mapRingHom (Vec n) (algebraMap K L) P)) a ↔
      StableAlong (geometric P) a := by
  unfold StableAlong
  simp_rw [← geometric_pull, ← laurent_map_pull, geometric_extension_iff]

theorem StableAlong.associated {a : Vec n} (hs : StableAlong F a)
    {Q : Laurent K n} (he : Associated F Q) : StableAlong Q a :=
  fun U hu ha => (he.map (pull U)).irreducible (hs U hu ha)

theorem core_associated_of_associated {a : Vec n} {Q : Laurent K n} (he : Associated F Q)
    (hf : spec a F ≠ 0) : Associated (core (spec a F)) (core (spec a Q)) :=
  (isCore_core hf).unique
    ((isCore_core ((he.map (spec a)).ne_zero_iff.mp hf)).transport (he.map (spec a)))

end Schinzel
