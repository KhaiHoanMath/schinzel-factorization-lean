module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section

/-!
# Algebraic integers of bounded degree and house

A bound on all complex conjugates of an algebraic integer bounds the
coefficients of its minimal polynomial. With the degree bounded as well,
this gives one finite set of possible images in a fixed algebraically
closed field, independent of the number field under consideration.
-/

noncomputable section
namespace Schinzel

open Module Polynomial NumberField

universe u v

/-- A common finite set contains the conjugates of all algebraic integers
of bounded house in fields of degree at most `D`. The bound is measured
over the complex numbers, but the conjugates may be taken in `E`. -/
theorem bounded_house_finite (E : Type v) [Field E] [CharZero E] [IsAlgClosed E]
    (D : ℕ) (B : ℝ) :
    ∃ S : Finset E, ∀ (L : Type u) [Field L] [NumberField L], finrank ℚ L ≤ D →
      ∀ z : L, IsIntegral ℤ z → (∀ σ : L →+* ℂ, ‖σ z‖ ≤ B) →
      ∀ σ : L →+* E, σ z ∈ S := by
  classical
  let C := Nat.ceil (max B 1 ^ D * D.choose (D / 2))
  have hS := bUnion_roots_finite (algebraMap ℤ E) D (Set.finite_Icc (-C : ℤ) C)
  refine ⟨hS.toFinset, ?_⟩
  intro L _ _ hd z hz hb σ
  rw [Set.Finite.mem_toFinset]
  simp only [Set.mem_iUnion]
  have hm := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz
  refine ⟨minpoly ℤ z, ⟨?_, fun i => ?_⟩, ?_⟩
  · rw [← (minpoly.monic hz).natDegree_map (algebraMap ℤ ℚ), ← hm]
    exact (minpoly.natDegree_le z).trans hd
  · rw [Set.mem_Icc, ← abs_le, ← @Int.cast_le ℝ]
    refine (Eq.trans_le ?_ (Embeddings.coeff_bdd_of_norm_le hb i)).trans ?_
    · rw [hm, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, Int.cast_abs]
    refine le_trans ?_ (Nat.le_ceil _)
    gcongr
    · exact le_max_right _ _
    · exact (Nat.choose_le_choose _ hd).trans (Nat.choose_le_middle _ _)
  · have hR := Embeddings.range_eval_eq_rootSet_minpoly L E z
    rw [hm, rootSet_map] at hR
    change σ z ∈ (minpoly ℤ z).rootSet E
    rw [← hR]
    exact ⟨σ, rfl⟩

end Schinzel
