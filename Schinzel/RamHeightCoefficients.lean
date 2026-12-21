module

public import Schinzel.RamHeightCritical
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-!
# Extracting rectangular coefficients

The monomials on an affine plane over an infinite field are distinct
characters of its multiplicative monoid. We extend their coefficient
map linearly to all functions on the plane. Only its values on
rectangular polynomials will be used.
-/

noncomputable section
namespace Schinzel.Critical.Pencil
open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K] {B D : ℕ}

def mon (K : Type*) [Field K] (j : Indices B D) (r : K × K) : K := r.1 ^ j.1.val * r.2 ^ j.2.val

theorem independent [Infinite K] :
    LinearIndependent K (mon (B := B) (D := D) K) := by
  let m : Indices B D → (K × K →* K) := fun j =>
    { toFun := mon K j
      map_one' := by simp [mon]
      map_mul' := by intros; simp [mon,mul_pow]; ring }
  have hpow {m n : ℕ} (h : ∀ x : K, x^m = x^n) : m = n := by
    have e : (X:K[X])^m = X^n := Polynomial.funext (by simpa using h)
    simpa using congrArg natDegree e
  apply (linearIndependent_monoidHom (K × K) K).comp m
  intro i j h
  apply Prod.ext <;> apply Fin.ext <;> apply hpow <;> intro x
  · simpa [m,mon] using DFunLike.congr_fun h (x,1)
  · simpa [m,mon] using DFunLike.congr_fun h (1,x)

variable [Infinite K]
theorem left_inverse (K : Type*) [Field K] [Infinite K] (B D : ℕ) :
    ∃ E : ((K × K) → K) →ₗ[K] (Indices B D → K),
      E ∘ₗ Fintype.linearCombination K (mon K) = LinearMap.id :=
  LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr independent.fintypeLinearCombination_injective)

def coeffs (K : Type*) [Field K] [Infinite K] (B D : ℕ) :=
  (left_inverse K B D).choose

theorem coeffs_mon (j : Indices B D) :
    coeffs K B D (mon K j) = Pi.single j 1 := by
  have h := LinearMap.congr_fun (left_inverse K B D).choose_spec (Pi.single j 1)
  simpa [coeffs,Fintype.linearCombination_apply,Pi.single_apply] using h

theorem recover {f : (K × K) → K} (h : f ∈ rect B D Prod.fst Prod.snd)
    (r : K × K) : row B D Prod.fst Prod.snd r ⬝ᵥ coeffs K B D f = f r := by
  refine Submodule.span_induction
    (p := fun g _ => row B D Prod.fst Prod.snd r ⬝ᵥ coeffs K B D g = g r)
    ?_ ?_ ?_ ?_ h
  · rintro _ ⟨j,rfl⟩
    change _ ⬝ᵥ coeffs K B D (mon K j) = _
    rw [coeffs_mon,dotProduct_single,mul_one]
  · rw [map_zero,dotProduct_zero]; rfl
  · intro f g _ _ hf hg
    rw [map_add,dotProduct_add,hf,hg]; rfl
  · intro c f _ hf
    rw [map_smul,dotProduct_smul,hf]; rfl

omit [Infinite K] in
theorem mono {B' D' : ℕ} (hb : B ≤ B') (hd : D ≤ D') :
    rect B D (Prod.fst : K × K → K) Prod.snd ≤ rect B' D' Prod.fst Prod.snd := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  exact monomial_mem ((Nat.le_of_lt_succ j.1.isLt).trans hb)
    ((Nat.le_of_lt_succ j.2.isLt).trans hd)

def lift (B D : ℕ) : ((K × K) → K) →ₗ[K] (Indices B D → K[X]) where
  toFun f i := Polynomial.C (coeffs K B D f i)
  map_add' f g := by ext i : 1; simp
  map_smul' a f := by ext i : 1; simp [Polynomial.smul_eq_C_mul]

end Schinzel.Critical.Pencil
