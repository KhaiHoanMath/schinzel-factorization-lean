module

public import Schinzel.GridGainIndexed
public import Schinzel.FibrePatchShift

@[expose] public section

/-!
# The entries of the minor on each sheet

The branch function is independent of the shift and of the sheet residue.
They reappear as a power of the root and a character of the residue group.
-/

noncomputable section
namespace Schinzel.IndexedDivisor
open Polynomial NumberField Real Grid Finset

variable {K : Type*} [Field K] [NumberField K] {F G : Polynomial (K[X])}
    {H : K[X]} {B L n d q P : ℕ} {v : InfinitePlace K} {M C₀ A τ : ℝ}
    (D : IndexedDivisor F G H B L n d M C₀ v) [NeZero q]

def branchValue (i : Fin n × Fin q) (j : ↥D.T) : ℂ :=
  Complex.exp (branchExponent B (gridResidue q i.2)
    (D.g (D.patch (D.label j)) (D.label j).val.1) (D.t (D.label j))) *
    (planeSpecialize B (upperCut G (G.natDegree - i.1.val))).eval₂ v.embedding (D.z j) /
      (archSum (planeSpecialize B G) v : ℂ)

theorem entry {I : Finset (Fin d)} (h : I ⊆ D.T) (u : ↥I ↪ CoverIndices d n L q) (i j : ↥I) :
    indexedCoverMatrix B n L q G v v.embedding D.z I u i j =
      D.z j ^ (u i).2.2.val *
        sheetCharacter (gridResidue q (u i).2.1) (D.label (D.index h j)).val.2 *
          D.branchValue ((u i).1, (u i).2.1) (D.index h j) := by
  have hp := D.power (D.index h j) (gridResidue q (u i).2.1)
  rw [show (gridResidue q (u i).2.1).val = (u i).2.1.val from
    ZMod.val_natCast_of_lt (u i).2.1.isLt] at hp
  rw [indexedCoverMatrix, Matrix.of_apply, cyclicTest, cyclicRow,
    planeSpecialize_coverRow (Nat.div_add_mod B q).symm, eval₂_mul, eval₂_pow,
    eval₂_X, pow_add, Nat.mul_comm _ (B/q), pow_mul, branchValue]
  change _ ^ _ * ((D.z (D.index h j)) ^ (B / q)) ^ (u i).2.1.val * _ / _ = _
  rw [hp]
  simp only [index]
  ring

/-- Approximate one function on each label. All the retained roots with
that label use the same coefficient vector. -/
def Approximants (q P : ℕ) [NeZero q] (A : ℝ) : Prop :=
  ∀ (i : Fin n × Fin q) (a : Fin n), ∃ p : Fin (2*P+1) → ℂ,
    (∀ x : ℂ, ‖x‖ = 1 → ‖fibreLaurent p x‖ ≤ 3) ∧
      ∀ j : ↥D.T, (D.label j).val.1 = a →
        ‖D.branchValue i j - fibreLaurent p (D.z j)‖ ≤ exp (-A)

theorem matrix_approx (hL : 0 < L) (hM : 12 ≤ M) (hB : (L:ℝ)*M^6 ≤ B)
    (hd : d ≤ n*B) (hτ : τ + M + π + 1 ≤ A) (ha : D.Approximants q P A)
    {I : Finset (Fin d)} (h : I ⊆ D.T) (u : ↥I ↪ CoverIndices d n L q) :
    ∃ p : ↥I → Fin n × Fin q → Fin (2*P+1) → ℂ,
      (∀ i t (x : ℂ), ‖x‖ = 1 → ‖fibreLaurent (p i t) x‖ ≤ 3) ∧
      ∀ i j, ‖indexedCoverMatrix B n L q G v v.embedding D.z I u i j -
        ∑ k : Fin (2*P+1), p i (D.coverSheet h q j) k *
          D.z j ^ (((u i).2.2.val : ℤ) + k.val - P)‖ ≤ exp (-τ) := by
  unfold Approximants at ha
  choose c hc he using ha
  let r (i : ↥I) := ((u i).1, (u i).2.1)
  let χ (i : ↥I) (t : Fin n × Fin q) : ℂ :=
    ZMod.stdAddChar (gridResidue q (u i).2.1 * gridResidue q t.2)
  refine ⟨fun i t k => χ i t * c (r i) t.1 k, ?_, ?_⟩
  · intro i t x hx
    have hn : ‖χ i t‖ = 1 := by unfold χ; rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    simpa only [fibreLaurent, mul_assoc, ← Finset.mul_sum, norm_mul, hn, one_mul] using
      hc (r i) t.1 x hx
  · intro i j
    have heq : χ i (D.coverSheet h q j) =
        sheetCharacter (gridResidue q (u i).2.1) (D.label (D.index h j)).val.2 := by
      simp only [χ, coverSheet, sheet, Equiv.apply_symm_apply, sheetCharacter, column]
    have hdiv : d / (n*q) ≤ B := by
      by_cases hn : n = 0
      · simp [hn]
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pos_of_ne_zero hn) (NeZero.pos q))
      refine (Nat.mul_div_le d _).trans (hd.trans ?_)
      rw [mul_right_comm]
      exact Nat.le_mul_of_pos_right _ (NeZero.pos q)
    have hl := (u i).2.2.isLt
    unfold coverShifts at hl
    rw [D.entry h]
    simp_rw [heq]
    exact D.shift_approximation hL hM hB (show (u i).2.2.val ≤ B by omega) (D.index h j)
      (gridResidue q (u i).2.1) _ hτ (he (r i) _ _ rfl)

end Schinzel.IndexedDivisor
