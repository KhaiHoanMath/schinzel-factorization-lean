module

public import Schinzel.BoxPigeonhole
public import Schinzel.CoverLaurentPull
public import Schinzel.PrimitiveLines

@[expose] public section

/-!
# Widths of a plane pullback

A representation of a direction a as V(B,1) controls the first
column of V once the second column is small. Applying the resulting
bounds to differences of exponents gives a constant depending only
on the original support. The same representation transports both
stability and the specialization, even after monomial normalization.
-/

namespace Schinzel
open Polynomial Matrix
open scoped Matrix

variable {K : Type*} [Field K] {J : Laurent K 2}

private theorem binary_preimage {x : Vec 2} {V : Mat 2}
    (hx : x ∈ (pull V J).coeff.support) :
    ∃ v ∈ J.coeff.support, v ᵥ* V = x := by
  change x ∈ (AddMonoidAlgebra.mapDomain V.vecMulLinear.toAddMonoidHom J).coeff.support at hx
  rw [AddMonoidAlgebra.coeff_mapDomain] at hx
  exact Finset.mem_image.mp (Finsupp.mapDomain_support hx)

private theorem binary_column {V : Mat 2} {j : Fin 2} {D T : ℕ} (t : Vec 2)
    (h : ∀ i, (V i j).natAbs * T ≤ D) :
    ((t ᵥ* V) j).natAbs * T ≤ ((t 0).natAbs + (t 1).natAbs) * D := by
  rw [vecMul_apply_eq_sum, Fin.sum_univ_two]
  refine (Nat.mul_le_mul_right T (Int.natAbs_add_le _ _)).trans ?_
  rw [add_mul, add_mul, Int.natAbs_mul, Int.natAbs_mul, mul_assoc, mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h 0)) (Nat.mul_le_mul_left _ (h 1))

private theorem binary_first_column {V : Mat 2} {a : Vec 2} {B M : ℕ}
    (ha : V *ᵥ ![(B : ℤ), 1] = a) (hB : B ≤ radius a)
    (hc : ∀ i, (V i 1).natAbs * M ≤ 8*B) (hM : 0 < M) (i : Fin 2) :
    (V i 0).natAbs * B ≤ 9*radius a := by
  have he : V i 0 * B = a i - V i 1 := by
    have hi := congrFun ha i
    simp [mulVec, dotProduct, Fin.sum_univ_two] at hi
    exact eq_sub_of_add_eq hi
  have hu := (Nat.le_mul_of_pos_right _ hM).trans (hc i)
  rw [← Int.natAbs_natCast B, ← Int.natAbs_mul, he]
  exact (Int.natAbs_sub_le _ _).trans (by have := inBox_radius a i; omega)

/-- The first width times B is bounded by a constant times the
size of the original direction. The second width is at most L. -/
theorem binary_pull_bounds (hr : FullRank J) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (a : Vec 2) (V : Mat 2) (B M L : ℕ),
      V.det ≠ 0 → V *ᵥ ![(B : ℤ), 1] = a → B ≤ radius a →
      (∀ i, (V i 1).natAbs * M ≤ 8*B) → 0 < M → C*B ≤ L*M →
      FullRank (pull V J) ∧
        ∀ v ∈ (pull V J).coeff.support, ∀ w ∈ (pull V J).coeff.support,
          (v 0 - w 0).natAbs * B ≤ C * radius a ∧ (v 1 - w 1).natAbs ≤ L := by
  let width (v : Vec 2) := (v 0).natAbs + (v 1).natAbs
  let N := (collisionSet J).sup width + 1
  refine ⟨N * 9, by unfold N; omega, fun a V B M L hv ha hB hc hM hL =>
    ⟨hr.pull hv, ?_⟩⟩
  intro v hv' w hw'
  obtain ⟨x, hx, rfl⟩ := binary_preimage hv'
  obtain ⟨y, hy, rfl⟩ := binary_preimage hw'
  have hxy : x - y ∈ collisionSet J :=
    Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
  have hn : width (x - y) ≤ N := (Finset.le_sup (f := width) hxy).trans (Nat.le_succ _)
  constructor
  · have h := (binary_column (x-y) (binary_first_column ha hB hc hM)).trans
      (Nat.mul_le_mul_right _ hn)
    simpa only [sub_vecMul, Pi.sub_apply, mul_assoc] using h
  · have h := (binary_column (x-y) hc).trans (Nat.mul_le_mul_right _ hn)
    rw [sub_vecMul, Pi.sub_apply, ← mul_assoc] at h
    apply Nat.le_of_mul_le_mul_right _ hM
    exact h.trans ((Nat.mul_le_mul_right B (Nat.mul_le_mul_left N (by decide : 8 ≤ 9))).trans hL)

/-- Monomial normalization preserves the line and its pullback stability. -/
theorem binary_pull_stable {V : Mat 2} {B : ℕ} {a : Vec 2} {F : Polynomial (K[X])}
    (hv : V.det ≠ 0) (ha : V *ᵥ ![(B : ℤ), 1] = a)
    (hs : StableAlong J a) (he : Associated (bivariateLaurent F) (pull V J)) :
    StableAlong (bivariateLaurent F) ![(B : ℤ), 1] ∧
      Associated (spec a J) (toLaurent (planeSpecialize B F)) := by
  constructor
  · rw [← ha] at hs
    intro U hu hb
    exact (he.map (pull U)).irreducible_iff.mpr (hs.pullback hv U hu hb)
  · have ht := he.symm.map (spec ![(B : ℤ), 1])
    rwa [spec_pull, ha, spec_bivariateLaurent] at ht

end Schinzel
