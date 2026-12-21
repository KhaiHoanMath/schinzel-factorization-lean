module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Nonsingular

@[expose] public section

/-!
# Choosing the isogenies in §7.6

Given a positive modulus, the lattices ℤa + eℤⁿ have a finite list of
basis matrices. The choice factors through reduction modulo e. The adjugate
transports exceptional hyperplanes even when the basis is not unimodular.
-/

namespace Schinzel

open Matrix
open scoped Matrix

abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

variable {n : ℕ}

/-- Directions outside the finitely many proper hyperplanes with normals in S. -/
def Generic (S : Finset (Vec n)) (a : Vec n) : Prop :=
  ∀ v ∈ S, v ≠ 0 → dotProduct v a ≠ 0

/-- The sublattice eℤⁿ. -/
def multiples (n e : ℕ) : Submodule ℤ (Vec n) :=
  LinearMap.range ((e : ℤ) • (LinearMap.id : Vec n →ₗ[ℤ] Vec n))

/-- The lattice ℤa + eℤⁿ in Theorem A. -/
def lattice (e : ℕ) (a : Vec n) : Submodule ℤ (Vec n) :=
  Submodule.span ℤ {a} ⊔ multiples n e

theorem mem_lattice (e : ℕ) (a : Vec n) : a ∈ lattice e a :=
  Submodule.mem_sup_left (Submodule.mem_span_singleton_self a)

theorem smul_mem_multiples (e : ℕ) (a : Vec n) : (e : ℤ) • a ∈ multiples n e :=
  ⟨a, rfl⟩

/-- A coordinatewise congruence gives the same lattice. -/
theorem lattice_congr {e : ℕ} {a b : Vec n}
    (hab : ∀ i, (a i : ZMod e) = (b i : ZMod e)) : lattice e a = lattice e b := by
  have aux : ∀ x y : Vec n, (∀ i, (x i : ZMod e) = (y i : ZMod e)) →
      lattice e x ≤ lattice e y := by
    intro x y heq
    have hdiv : ∀ i, ∃ z : ℤ, x i - y i = (e : ℤ) * z :=
      fun i ↦ (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (heq i).symm
    choose z hz using hdiv
    have hsub : x - y ∈ multiples n e := by
      refine ⟨z, ?_⟩
      funext i
      exact (hz i).symm
    refine sup_le ((Submodule.span_singleton_le_iff_mem x _).mpr ?_) le_sup_right
    exact Submodule.mem_sup.mpr
      ⟨y, Submodule.mem_span_singleton_self y, x - y, hsub, add_sub_cancel ..⟩
  exact le_antisymm (aux a b hab) (aux b a (fun i ↦ (hab i).symm))

/-- Multiplication by e embeds the ambient free module into the lattice. -/
theorem lattice_finrank {e : ℕ} (he : 0 < e) (a : Vec n) :
    Module.finrank ℤ (lattice e a) = Module.finrank ℤ (Vec n) := by
  have hi : Function.Injective ((e : ℤ) • (LinearMap.id : Vec n →ₗ[ℤ] Vec n)) :=
    smul_right_injective (Vec n) (Int.natCast_ne_zero.mpr he.ne')
  apply le_antisymm (Submodule.finrank_le _)
  rw [← LinearMap.finrank_range_of_inj hi]
  exact Submodule.finrank_mono (show multiples n e ≤ lattice e a from le_sup_right)

/-- The PID freeness theorem gives an integral basis of the lattice. -/
theorem lattice_basis {e : ℕ} (he : 0 < e) (a : Vec n) :
    ∃ U : Mat n, U.det ≠ 0 ∧ U.mulVecLin.range = lattice e a := by
  let f : Vec n ≃ₗ[ℤ] lattice e a :=
    LinearEquiv.ofFinrankEq _ _ (lattice_finrank he a).symm
  let g := (lattice e a).subtype.comp f.toLinearMap
  let U := LinearMap.toMatrix' g
  have hu : ∀ x : Vec n, U.mulVec x = (f x).val :=
    fun x ↦ LinearMap.toMatrix'_mulVec g x
  refine ⟨U, ?_, ?_⟩
  · apply Matrix.nonsingular_iff_det_ne_zero.mp
    apply Matrix.Nonsingular.of_linearIndependent_col
    apply Matrix.mulVec_injective_iff.mp
    intro x y h
    rw [hu, hu] at h
    exact f.injective (Subtype.ext h)
  · ext x
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      rw [Matrix.mulVecLin_apply, hu]
      exact (f y).property
    · intro hx
      obtain ⟨y, hy⟩ := f.surjective ⟨x, hx⟩
      exact ⟨y, (hu y).trans (congrArg Subtype.val hy)⟩

/-- The basis matrix can be fixed separately for each residue class of a. -/
theorem residue_isogenies {e : ℕ} (he : 0 < e) :
    ∃ U : (Fin n → ZMod e) → Mat n, (∀ r, (U r).det ≠ 0) ∧
      ∀ a : Vec n, (U (fun i ↦ (a i : ZMod e))).mulVecLin.range = lattice e a := by
  let lift : (Fin n → ZMod e) → Vec n := fun r i ↦ ZMod.cast (r i)
  choose U hU hL using fun r ↦ lattice_basis he (lift r)
  refine ⟨U, hU, fun a ↦ (hL _).trans (lattice_congr ?_)⟩
  exact fun i ↦ ZMod.intCast_zmod_cast _

/-- A finite list of nonsingular matrices with the factorization a = U b. -/
theorem finite_isogenies {n : ℕ} {e : ℕ} (he : 0 < e) :
    ∃ 𝒰 : Finset (Mat n), (∀ U ∈ 𝒰, U.det ≠ 0) ∧
      ∀ a : Vec n, ∃ U ∈ 𝒰, U.mulVecLin.range = lattice e a ∧
        ∃ b : Vec n, U.mulVec b = a := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨U, hU, hL⟩ := residue_isogenies (n := n) he
  refine ⟨Finset.univ.image U, ?_, ?_⟩
  · intro M hM
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hM
    exact hU r
  · intro a
    refine ⟨_, Finset.mem_image_of_mem U (Finset.mem_univ _), hL a, ?_⟩
    exact LinearMap.mem_range.mp ((hL a).symm ▸ mem_lattice e a)

/-- Adjoining eℤⁿ to U L recovers the entire image of U when b belongs to L. -/
theorem map_sup_multiples {n e : ℕ} {a b : Vec n} {U : Mat n}
    {L : Submodule ℤ (Vec n)} (hU : U.mulVecLin.range = lattice e a)
    (hab : U.mulVec b = a) (hb : b ∈ L) :
    L.map U.mulVecLin ⊔ multiples n e = U.mulVecLin.range := by
  apply le_antisymm
  · exact sup_le LinearMap.map_le_range (hU.symm ▸ (show multiples n e ≤ lattice e a from le_sup_right))
  · rw [hU]
    exact sup_le_sup ((Submodule.span_singleton_le_iff_mem a _).mpr
      (Submodule.mem_map.mpr ⟨b, hb, hab⟩)) le_rfl

/-- Every integral relation on b gives an integral relation on U b by the adjugate. -/
theorem transfer_generic {n : ℕ} (U : Mat n) (hU : U.det ≠ 0) (S : Finset (Vec n)) :
    ∃ T : Finset (Vec n), ∀ b : Vec n, Generic T (U.mulVec b) → Generic S b := by
  classical
  refine ⟨S.image (fun v ↦ v ᵥ* U.adjugate), ?_⟩
  intro b hb v hv hv0 heq
  have hadj : (v ᵥ* U.adjugate) ᵥ* U = U.det • v := by
    rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
  have hnz : v ᵥ* U.adjugate ≠ 0 := by
    intro hz
    rw [hz, zero_vecMul] at hadj
    exact smul_ne_zero hU hv0 hadj.symm
  apply hb _ (Finset.mem_image_of_mem _ hv) hnz
  rw [dotProduct_mulVec, hadj, smul_dotProduct, heq, smul_zero]

/-- The inequality ν(a) > N, allowing ν(a) = ∞. -/
def NoShortRelation (N : ℕ) (a : Vec n) : Prop :=
  ∀ v : Vec n, v ≠ 0 → (∀ i, (v i).natAbs ≤ N) → dotProduct v a ≠ 0

/-- The closed box of integral normals of sup norm at most N. -/
def shortNormals (n N : ℕ) : Finset (Vec n) :=
  Finset.univ.image (fun (x : Fin n → Fin (2*N + 1)) i ↦ ((x i).val : ℤ) - N)

theorem mem_shortNormals {N : ℕ} {v : Vec n} :
    v ∈ shortNormals n N ↔ ∀ i, (v i).natAbs ≤ N := by
  unfold shortNormals
  constructor
  · intro hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    intro i
    have hi := (x i).isLt
    dsimp only
    omega
  · intro hv
    let x : Fin n → Fin (2*N + 1) :=
      fun i ↦ ⟨(v i + (N : ℤ)).toNat, by have := hv i; omega⟩
    refine Finset.mem_image.mpr ⟨x, Finset.mem_univ _, ?_⟩
    funext i
    dsimp only [x]
    have := hv i
    omega

/-- Bounding the shortest relation amounts exactly to excluding finitely many hyperplanes. -/
theorem eventually_generic_iff {n : ℕ} (P : Vec n → Prop) :
    (∃ S : Finset (Vec n), ∀ a, Generic S a → P a) ↔
    (∃ N : ℕ, ∀ a, NoShortRelation N a → P a) := by
  constructor
  · rintro ⟨S, hS⟩
    let norm : Vec n → ℕ := fun v ↦ Finset.univ.sup (fun i ↦ (v i).natAbs)
    refine ⟨S.sup norm, fun a ha ↦ hS a ?_⟩
    intro v hv hne
    apply ha v hne
    intro i
    exact (Finset.le_sup (f := fun j ↦ (v j).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := norm) hv)
  · rintro ⟨N, hN⟩
    exact ⟨shortNormals n N, fun a ha ↦ hN a (fun v hv hn ↦
      ha v (mem_shortNormals.mpr hn) hv)⟩

end Schinzel
