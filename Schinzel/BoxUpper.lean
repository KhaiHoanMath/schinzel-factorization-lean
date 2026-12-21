module

public import Schinzel.BoxDimension
public import Schinzel.FactorExistence
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# The effect of two equations on the dimension of a box

For an algebra homomorphism annihilating an irreducible F and a
Laurent polynomial G outside the ideal (F), first pass to the quotient by F. Write d(B)
for the dimension of the image of the radius-B window in this quotient.
Multiplication by F bounds d(B+C) by the number of monomials in an outer
shell of thickness C. Multiplication by G in the quotient then bounds
the dimension for the original map by d(B+C) − d(B).

Summing the second inequality across B successive shells gains a further
factor of B. Both multiplication arguments use inclusions of supports only.
-/

namespace Schinzel
noncomputable section
open Module

variable {K : Type*} [Field K] {n C : ℕ} {F G : Laurent K n}
    {E : Type*} [CommRing E] [Algebra K E] {φ : Laurent K n →ₐ[K] E}

/-- Dimension of the images of the monomials of radius at most B. -/
def imageDim (φ : Laurent K n →ₐ[K] E) (B : ℕ) : ℕ :=
  finrank K ((window K n B).map φ.toLinearMap)

/-- The same dimension after imposing just the equation F = 0. -/
def quotDim (F : Laurent K n) (B : ℕ) : ℕ :=
  imageDim (Ideal.Quotient.mkₐ K (Ideal.span {F})) B

lemma imageDim_mono (φ : Laurent K n →ₐ[K] E) : Monotone (imageDim φ) := by
  intro B D h
  exact Submodule.finrank_mono (Submodule.map_mono (window_mono h))

/-- Multiplication by a nonzero element of a domain identifies the
smaller space with a subspace of the kernel in the larger one. -/
private lemma mul_dimension {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
    (U V : Submodule K A) [Module.Finite K V] (ψ : A →ₐ[K] E) (a : A)
    (ha : a ≠ 0) (hψ : ψ a = 0) (hUV : ∀ x ∈ U, a * x ∈ V) :
    finrank K (V.map ψ.toLinearMap) + finrank K U ≤ finrank K V := by
  let f := ψ.toLinearMap.domRestrict V
  let i : U →ₗ[K] V := (LinearMap.mulLeft K a).restrict hUV
  let j : U →ₗ[K] LinearMap.ker f := i.codRestrict _ (by
    intro x
    change ψ (a * ↑x) = 0
    rw [map_mul, hψ, zero_mul])
  have hj : Function.Injective j := by
    intro x y he
    apply Subtype.ext
    apply mul_right_injective₀ ha
    exact congrArg (fun z : LinearMap.ker f => (↑(z.val) : A)) he
  have hk := LinearMap.finrank_le_finrank_of_injective hj
  rw [← LinearMap.range_domRestrict]
  exact (Nat.add_le_add_left hk _).trans_eq f.finrank_range_add_finrank_ker

theorem quotDim_bound (hF : F ≠ 0) (hf : F ∈ window K n C) (B : ℕ) :
    quotDim F (B+C) + (2*B+1)^n ≤ (2*(B+C)+1)^n := by
  rw [← finrank_window K n B, ← finrank_window K n (B+C)]
  refine mul_dimension (window K n B) (window K n (B+C))
    (Ideal.Quotient.mkₐ K (Ideal.span {F})) F hF ?_ ?_
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  · intro x hx
    rw [mul_comm]
    exact window_mul hx hf

/-- Modulo F, multiplication by the residue class of G is injective.
Its image from radius B lies in the kernel of φ at radius B+C. -/
theorem imageDim_step (hF : Irreducible F) (hne : ¬ F ∣ G)
    (hg : G ∈ window K n C) (hfφ : φ F = 0) (hgφ : φ G = 0) (B : ℕ) :
    imageDim φ (B+C) + quotDim F B ≤ quotDim F (B+C) := by
  let _ := laurent_ufd K n
  let I : Ideal (Laurent K n) := Ideal.span {F}
  have : I.IsPrime := (Ideal.span_singleton_prime hF.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF)
  let π := Ideal.Quotient.mkₐ K I
  have hπ : π G ≠ 0 := by
    intro h
    have hd : F ∣ G := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    exact hne hd
  have hI : ∀ x ∈ I, φ x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, hfφ, zero_mul]
  let ψ := Ideal.Quotient.liftₐ I φ hI
  have hm : ∀ x ∈ (window K n B).map π.toLinearMap,
      π G * x ∈ (window K n (B+C)).map π.toLinearMap := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y * G, window_mul hy hg, by rw [AlgHom.toLinearMap_apply, map_mul, mul_comm]; rfl⟩
  have h := mul_dimension ((window K n B).map π.toLinearMap)
    ((window K n (B+C)).map π.toLinearMap) ψ (π G) hπ hgφ hm
  rw [← Submodule.map_comp] at h
  exact h

/-- Sum the successive increments of the one-equation Hilbert function.
Monotonicity allows a common lower bound for the dimension at each step. -/
theorem imageDim_iterate (hF : Irreducible F) (hne : ¬ F ∣ G)
    (hg : G ∈ window K n C) (hfφ : φ F = 0) (hgφ : φ G = 0) (D B : ℕ) :
    imageDim φ D * B + quotDim F D ≤ quotDim F (D + C*B) := by
  induction B with
  | zero => simp
  | succ B ih =>
    have h := imageDim_step hF hne hg hfφ hgφ (D + C*B)
    have hm := imageDim_mono φ (show D ≤ D + C*B + C by omega)
    rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc D]
    omega

theorem imageDim_mul_le (hF : Irreducible F)
    (hne : ¬ F ∣ G) (hg : G ∈ window K n C) (hfφ : φ F = 0) (hgφ : φ G = 0)
    (B : ℕ) : imageDim φ (C*B) * B ≤ quotDim F (2*C*B) := by
  have h := imageDim_iterate hF hne hg hfφ hgφ (C*B) B
  rw [show 2*C*B = C*B + C*B by ring]
  exact (Nat.le_add_right _ _).trans h

/-- The image on a box of radius C B for an irreducible F and a G outside the ideal (F).
The bound is uniform in the target algebra and needs no geometric
hypothesis on its points or residue fields. -/
theorem imageDim_bound (hF : Irreducible F)
    (hne : ¬ F ∣ G) (hf : F ∈ window K n C) (hg : G ∈ window K n C)
    (hfφ : φ F = 0) (hgφ : φ G = 0) (B : ℕ) :
    imageDim φ (C*B) * B + (2*(2*C*B)+1)^n ≤ (2*(2*C*B+C)+1)^n := by
  have h := imageDim_mul_le hF hne hg hfφ hgφ B
  have hm : quotDim F (2*C*B) ≤ quotDim F (2*C*B+C) :=
    imageDim_mono _ (Nat.le_add_right _ _)
  exact (Nat.add_le_add_right (h.trans hm) _).trans (quotDim_bound hF.ne_zero hf (2*C*B))

end
end Schinzel
