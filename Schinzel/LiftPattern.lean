module

public import Schinzel.Specialization
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.Matrix.RowCol

@[expose] public section

/-!
# Lifting a fixed system of exponent equalities

The directions `a` for which `A b = B a` is soluble form a lattice.
If its rank drops, one fixed nonzero integral equation excludes them.
Otherwise a multiple of each coordinate vector belongs to this lattice.
Replacing one of those columns by the specified solution gives a lift
on a nonsingular cover even when the direction is imprimitive.
-/

namespace Schinzel
open Matrix Module
open scoped Matrix

variable {n : ℕ}

/-- An integral lattice of smaller rank has a nonzero integral normal. -/
theorem exists_lattice_normal (L : Submodule ℤ (Vec n))
    (hl : finrank ℤ L ≠ finrank ℤ (Vec n)) :
    ∃ v : Vec n, v ≠ 0 ∧ ∀ a ∈ L, v ⬝ᵥ a = 0 := by
  obtain ⟨r, s⟩ := L.smithNormalForm (Pi.basisFun ℤ (Fin n))
  have h : ¬ Function.Surjective s.f := by
    intro hs
    apply hl
    rw [finrank_eq_card_basis s.bN, finrank_eq_card_basis s.bM]
    exact Fintype.card_congr (Equiv.ofBijective s.f ⟨s.f.injective, hs⟩)
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hi' : i ∉ Set.range s.f := by rintro ⟨j,hj⟩; exact hi j hj
  obtain ⟨v, hv⟩ := (dotProductEquiv ℤ (Fin n)).surjective (s.bM.coord i)
  refine ⟨v, ?_, ?_⟩
  · rintro rfl
    have h' : s.bM.coord i (s.bM i) = 0 := by rw [← hv, map_zero]; rfl
    simp [Basis.coord_apply] at h'
  · intro a ha
    change (dotProductEquiv ℤ (Fin n) v) a = _
    rw [hv]
    exact LinearMap.mem_ker.mp (s.le_ker_coord_of_notMem_range hi' ha)

private theorem det_identity_update (i : Fin n) (a : Vec n) :
    ((1 : Mat n).updateCol i a).det = a i := by
  have h : (fun k ↦ ∑ j, a j • (1 : Mat n) k j) = a := by
    funext k
    simp [Matrix.one_apply]
  have h' := det_updateCol_sum (1 : Mat n) i a
  rwa [h, det_one, smul_eq_mul, mul_one] at h'

variable {α β : Type*} [Fintype β]

/-- Lift the given solution with a distinguished coordinate direction.
The other columns may be chosen independently of the solution. -/
theorem lift_pattern_single (i : Fin n) (A : Matrix α β ℤ) (B : Matrix α (Fin n) ℤ) :
    Outside (fun a : Vec n => ∀ b : β → ℤ, A *ᵥ b = B *ᵥ a →
      ∃ (U : Mat n) (V : Matrix β (Fin n) ℤ),
        U.det ≠ 0 ∧ U *ᵥ Pi.single i 1 = a ∧ V *ᵥ Pi.single i 1 = b ∧ A * V = B * U) := by
  let L := Submodule.comap B.mulVecLin A.mulVecLin.range
  by_cases hr : finrank ℤ L = finrank ℤ (Vec n)
  · let _ : Finite (Vec n ⧸ L.toAddSubgroup) := L.finiteQuotientOfFreeOfRankEq hr
    let d := (L.toAddSubgroup.index : ℤ)
    have hd : d ≠ 0 := Int.natCast_ne_zero.mpr (Nat.card_pos (α := Vec n ⧸ L.toAddSubgroup)).ne'
    have hmem (x : Vec n) : d • x ∈ L := by
      unfold d
      rw [natCast_zsmul]
      exact L.toAddSubgroup.nsmul_index_mem x
    have hcol (j : Fin n) : ∃ y : β → ℤ, A *ᵥ y = B *ᵥ (d • Pi.single j 1) :=
      hmem (Pi.single j 1)
    choose y hy using hcol
    let W : Matrix β (Fin n) ℤ := Matrix.of fun k j ↦ y j k
    have he : A * W = B * (d • (1 : Mat n)) := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one W, smul_mulVec, one_mulVec]
      exact hy j
    refine ⟨{Pi.single i 1}, ?_⟩
    intro a ha b hb
    have hai : a i ≠ 0 := by
      have hne : (Pi.single i 1 : Vec n) ≠ 0 := by
        intro h
        have := congrFun h i
        simp at this
      have he' := ha _ (Finset.mem_singleton_self _) hne
      rwa [single_dotProduct, one_mul] at he'
    refine ⟨(d • (1 : Mat n)).updateCol i a, W.updateCol i b, ?_, ?_, ?_, ?_⟩
    · rw [det_updateCol_smul_left, det_identity_update]
      exact mul_ne_zero (pow_ne_zero _ hd) hai
    · rw [mulVec_single_one]; exact funext fun _ => updateCol_self
    · rw [mulVec_single_one]; exact funext fun _ => updateCol_self
    · rw [mul_updateCol, mul_updateCol, he, hb]
  · obtain ⟨v, hv, hL⟩ := exists_lattice_normal L hr
    exact ⟨{v}, fun a ha b hb =>
      (ha v (Finset.mem_singleton_self _) hv (hL a ⟨b, hb⟩)).elim⟩

/-- A fixed system of simultaneous exponent equalities lifts outside
finitely many hyperplanes, with no rank assumption on the system. -/
theorem lift_pattern (hn : 0 < n) (A : Matrix α β ℤ) (B : Matrix α (Fin n) ℤ) :
    Outside (fun a : Vec n => ∀ b : β → ℤ, A *ᵥ b = B *ᵥ a →
      ∃ (U : Mat n) (V : Matrix β (Fin n) ℤ) (c : Vec n),
        U.det ≠ 0 ∧ U *ᵥ c = a ∧ V *ᵥ c = b ∧ A * V = B * U) := by
  refine (lift_pattern_single ⟨0, hn⟩ A B).mono ?_
  intro a h b he
  obtain ⟨U,V,hU,hu,hv,h'⟩ := h b he
  exact ⟨U,V,_,hU,hu,hv,h'⟩

end Schinzel
