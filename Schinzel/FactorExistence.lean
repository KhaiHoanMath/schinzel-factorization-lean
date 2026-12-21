module

public import Schinzel.Lattice
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-!
# Factorization of multivariate Laurent polynomials

A Laurent polynomial can be multiplied by an ordinary monomial to clear all
negative exponents. This identifies its multiplicative monoid with the
localization of the polynomial monoid at the monomials, so unique
factorization passes to Laurent polynomials. We also record Noetherianity
via finite generation of the exponent group.
-/

namespace Schinzel

variable {K : Type*} [Field K] {n : ℕ}

/-- Laurent polynomials form a Noetherian ring over any field. -/
theorem laurent_noetherian (K : Type*) [Field K] (n : ℕ) :
    IsNoetherianRing (AddMonoidAlgebra K (Vec n)) :=
  Algebra.FiniteType.isNoetherianRing K _

/-- Ordinary monomials have exponent vectors with nonnegative entries. -/
def exponentInclusion (n : ℕ) : (Fin n →₀ ℕ) →+ Vec n where
  toFun v i := v i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem exponentInclusion_injective (n : ℕ) : Function.Injective (exponentInclusion n) := by
  intro v w h
  ext i
  exact Int.ofNat_injective (congrFun h i)

/-- The inclusion K[X₁,…,Xₙ] → K[X₁±¹,…,Xₙ±¹]. -/
noncomputable def polyToLaurent (K : Type*) [Field K] (n : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] AddMonoidAlgebra K (Vec n) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (exponentInclusion n)

theorem polyToLaurent_injective :
    Function.Injective (polyToLaurent K n) :=
  AddMonoidAlgebra.mapDomain_injective (exponentInclusion_injective n)

theorem polyToLaurent_single (v : Fin n →₀ ℕ) (a : K) :
    polyToLaurent K n (.single v a) = .single (exponentInclusion n v) a :=
  AddMonoidAlgebra.mapDomain_single

/-- Every Laurent polynomial becomes an ordinary polynomial after multiplication
by a single monomial with nonnegative exponents. -/
theorem clear_laurent (F : AddMonoidAlgebra K (Vec n)) :
    ∃ (m : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) K),
      F * polyToLaurent K n (.single m 1) = polyToLaurent K n P := by
  induction F using AddMonoidAlgebra.induction_on with
  | of v =>
    let p : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (v i).toNat
    let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (-v i).toNat
    have h : v + exponentInclusion n m = exponentInclusion n p := by
      funext i
      change v i + ((-v i).toNat : ℤ) = ((v i).toNat : ℤ)
      omega
    refine ⟨m, .single p 1, ?_⟩
    rw [AddMonoidAlgebra.of_apply, polyToLaurent_single, polyToLaurent_single,
      AddMonoidAlgebra.single_mul_single, one_mul]
    exact congrArg (fun u ↦ AddMonoidAlgebra.single u (1 : K)) h
  | add x y hx hy =>
    obtain ⟨m, P, hp⟩ := hx
    obtain ⟨k, Q, hq⟩ := hy
    refine ⟨m + k, P * .single k 1 + Q * .single m 1, ?_⟩
    have hs : (AddMonoidAlgebra.single (m + k) (1 : K)) =
        .single m 1 * .single k 1 := by rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rw [hs, map_mul, add_mul, ← mul_assoc, hp, mul_left_comm y, hq, map_add, map_mul,
      map_mul, mul_comm _ (polyToLaurent K n Q)]
  | smul r F ih =>
    obtain ⟨m, P, hp⟩ := ih
    exact ⟨m, r • P, by rw [smul_mul_assoc, hp, map_smul]⟩

/-- The submonoid of ordinary monomials with coefficient one. -/
noncomputable def unitMonomials (K : Type*) [Field K] (n : ℕ) :
    Submonoid (MvPolynomial (Fin n) K) :=
  MonoidHom.mrange (AddMonoidAlgebra.of K (Fin n →₀ ℕ))

/-- Laurent polynomials are obtained by inverting ordinary monomials. -/
noncomputable def laurentLocalization (K : Type*) [Field K] (n : ℕ) :
    (unitMonomials K n).LocalizationMap (AddMonoidAlgebra K (Vec n)) := by
  apply (polyToLaurent K n).toMonoidHom.toLocalizationMap
  · rintro ⟨u, ⟨m, rfl⟩⟩
    change IsUnit (polyToLaurent K n (AddMonoidAlgebra.of K _ m))
    rw [AddMonoidAlgebra.of_apply, polyToLaurent_single]
    exact (Group.isUnit (Multiplicative.ofAdd (exponentInclusion n m.toAdd))).map
      (AddMonoidAlgebra.of K (Vec n))
  · intro F
    obtain ⟨m, P, hp⟩ := clear_laurent F
    exact ⟨⟨P, ⟨.single m 1, ⟨.ofAdd m, rfl⟩⟩⟩, hp⟩
  · intro x y h
    exact ⟨1, congrArg (fun z ↦ 1 * z) (polyToLaurent_injective h)⟩

/-- Multivariate Laurent polynomials over a field have unique factorization. -/
theorem laurent_ufd (K : Type*) [Field K] (n : ℕ) :
    UniqueFactorizationMonoid (AddMonoidAlgebra K (Vec n)) :=
  (laurentLocalization K n).uniqueFactorizationMonoid

/-- The list of irreducible factors is taken up to an overall unit, as in Theorem A. -/
theorem exists_factorization {F : AddMonoidAlgebra K (Vec n)} (hF : F ≠ 0) :
    ∃ l : List (AddMonoidAlgebra K (Vec n)), (∀ J ∈ l, Irreducible J) ∧ Associated F l.prod := by
  let _ := laurent_ufd K n
  obtain ⟨s, hi, hs⟩ := WfDvdMonoid.exists_factors F hF
  refine ⟨s.toList, ?_, ?_⟩
  · simpa using hi
  · simpa using hs.symm

end Schinzel
