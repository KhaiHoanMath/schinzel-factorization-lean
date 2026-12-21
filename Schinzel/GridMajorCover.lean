module

public import Schinzel.GridNear
public import Schinzel.GridConvolutionPhase

@[expose] public section

/-!
# The major and minor windows in the cyclic indexing

Every nonzero frequency counted in the major estimate has a window
representative. A frequency covered more than once still contributes
only once to the left side. For the minor estimate both sides already
count pairs, so the change of indexing is an equality.
-/

namespace Schinzel.Grid
open Finset
variable {B Q n q : ℕ} [NeZero B] [NeZero q]

theorem nearMass_le_window (I : Fin n → Finset (ZMod B)) (q : ℕ) [NeZero q] (hQ : 0 < Q) :
    nearMass I Q q ≤ ∑ i, ∑ b : ZMod q, ∑ j ∈ nearWindow B Q q b.val,
      ‖coeff (I i) (roundingShift B b + j)‖ ^ 2 := by
  classical
  let T (x : ZMod B) := ∑ b : ZMod q, ∑ j ∈ nearWindow B Q q b.val,
    if x = roundingShift B b + j then power I x else 0
  have hn (x : ZMod B) (b : ZMod q) (j : ZMod B) :
      0 ≤ if x = roundingShift B b + j then power I x else 0 := by
    split
    · exact power_nonneg I x
    · exact le_rfl
  have ht (x : ZMod B) : 0 ≤ T x :=
    sum_nonneg fun b _ => sum_nonneg fun j _ => hn x b j
  rw [nearMass]
  refine le_trans (b := ∑ x ∈ univ.erase (0 : ZMod B), T x) ?_ ?_
  · apply sum_le_sum
    intro x hx
    split_ifs with h
    · obtain ⟨a, lo, hi⟩ := h
      obtain ⟨b, hb, j, hj, he⟩ := near_hit (NeZero.pos q) hQ x (mem_erase.mp hx).1 lo hi
      have hb' := ZMod.val_natCast_of_lt (mem_range.mp hb)
      have hj' : j ∈ nearWindow B Q q (b : ZMod q).val := by rwa [hb']
      have he' : x = roundingShift B (b : ZMod q) + j := by rw [roundingShift, hb', he]
      unfold T
      refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun k _ => hn x a k)
        (mem_univ (b : ZMod q)))
      refine le_trans ?_ (single_le_sum (fun k _ => hn x (b : ZMod q) k) hj')
      rw [ite_eq_left he']
    · exact ht x
  · refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun x _ _ => ht x)).trans ?_
    unfold T
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (ZMod q)))]
    apply sum_le_sum
    intro b _
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin n))) (t := nearWindow B Q q b.val)]
    apply sum_le_sum
    intro j _
    simp [power]

theorem minor_eq_window (I : Fin n → Finset (ZMod B)) (Q q : ℕ) [NeZero q] :
    minor I Q q = ∑ i, ∑ b : ZMod q, ∑ j ∈ window B Q q,
      (1 / ((q : ℝ) * j)) * ‖coeff (I i) (roundingShift B b + (j : ZMod B))‖ ^ 2 := by
  rw [minor, sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (ZMod q)))]
  symm
  refine sum_bij (fun b _ => b.val) (fun b _ => mem_range.mpr b.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective _ h)
    (fun b hb => ⟨b, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hb)⟩) ?_
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [power, Nat.cast_add, roundingShift, ← mul_sum]
  ring

end Schinzel.Grid
