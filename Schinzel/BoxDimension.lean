module

public import Schinzel.TheoremA
public import Mathlib.Algebra.MonoidAlgebra.Module

@[expose] public section

/-!
# Finite-dimensional boxes of Laurent polynomials

Restricting all exponents to a box of radius `B` gives a vector space
with one independent coefficient for each of the `(2B+1)^n` lattice points.
Products add the radii.
-/

noncomputable section

namespace Schinzel

variable {K : Type*} [Field K] {n B C : ℕ} {P Q : Laurent K n}

/-- The closed box of integral exponents of sup norm at most `B`. -/
def inBox {n : ℕ} (B : ℕ) (v : Vec n) : Prop := ∀ i, (v i).natAbs ≤ B

/-- The vector space spanned by Laurent monomials in this box. -/
def window (K : Type*) [Field K] (n B : ℕ) : Submodule K (Laurent K n) :=
  AddMonoidAlgebra.supported K K (shortNormals n B : Set (Vec n))

theorem mem_window : P ∈ window K n B ↔ ∀ v ∈ P.coeff.support, inBox B v := by
  rw [window, AddMonoidAlgebra.mem_supported]
  exact ⟨fun h _ hv ↦ mem_shortNormals.mp (h hv),
    fun h _ hv ↦ mem_shortNormals.mpr (h _ hv)⟩

theorem window_mono (h : B ≤ C) : window K n B ≤ window K n C := by
  intro P hp
  exact mem_window.mpr fun v hv i ↦ (mem_window.mp hp v hv i).trans h

theorem window_mul (hp : P ∈ window K n B) (hq : Q ∈ window K n C) :
    P * Q ∈ window K n (B + C) := by
  refine mem_window.mpr fun z hz ↦ ?_
  obtain ⟨v, hv, w, hw, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset P Q hz)
  intro i
  exact (Int.natAbs_add_le (v i) (w i)).trans
    (Nat.add_le_add (mem_window.mp hp v hv i) (mem_window.mp hq w hw i))

theorem single_mem_window {v : Vec n} (hv : inBox B v) (r : K) :
    AddMonoidAlgebra.single v r ∈ window K n B := by
  apply mem_window.mpr
  rw [AddMonoidAlgebra.coeff_single]
  intro w hw
  rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hw)]

theorem exists_window (P : Laurent K n) : ∃ B, P ∈ window K n B := by
  let radius : Vec n → ℕ := fun v ↦ Finset.univ.sup fun i ↦ (v i).natAbs
  refine ⟨P.coeff.support.sup radius, mem_window.mpr fun v hv i ↦ ?_⟩
  exact (Finset.le_sup (f := fun j ↦ (v j).natAbs) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := radius) hv)

theorem card_shortNormals (n B : ℕ) : (shortNormals n B).card = (2 * B + 1) ^ n := by
  unfold shortNormals
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  intro x y he
  funext i
  have h : ((x i).val : ℤ) - B = ((y i).val : ℤ) - B := congrFun he i
  exact Fin.ext (Int.ofNat_injective (sub_left_injective h))

/-- A coefficient vector indexed by the box gives precisely one Laurent
polynomial in the window. -/
def windowEquiv (K : Type*) [Field K] (n B : ℕ) :
    window K n B ≃ₗ[K] (↥(shortNormals n B) → K) := by
  let s : Set (Vec n) := ↑(shortNormals n B)
  let e := AddMonoidAlgebra.coeffLinearEquiv (S := K) (M := Vec n) K
  have he : Submodule.map e.toLinearMap (window K n B) = Finsupp.supported K K s :=
    Submodule.map_comap_eq_of_surjective (f := e.toLinearMap) e.surjective _
  exact (e.ofSubmodules _ _ he).trans
    ((Finsupp.supportedEquivFinsupp s).trans (Finsupp.linearEquivFunOnFinite K K _))

instance window_finite (K : Type*) [Field K] (n B : ℕ) :
    Module.Finite K (window K n B) :=
  Module.Finite.equiv (windowEquiv K n B).symm

theorem window_free (K : Type*) [Field K] (n B : ℕ) :
    Module.Free K (window K n B) := inferInstance

theorem finrank_window (K : Type*) [Field K] (n B : ℕ) :
    Module.finrank K (window K n B) = (2 * B + 1) ^ n := by
  rw [(windowEquiv K n B).finrank_eq, Module.finrank_pi, Fintype.card_coe, card_shortNormals]

end Schinzel
