module

public import Schinzel.CoverSpecialize
public import Schinzel.CoverLeading

@[expose] public section

/-!
# The rows on the cover are ordinary truncations after specialization

The gap between consecutive blocks in P(x,x^B) absorbs multiplication
by x^δ whenever δ + L < B. Moving the cut δ steps to the left therefore
gives exactly the row on the cover. The bounds for an ordinary truncation
can then be applied without a second height estimate.
-/

namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {P Q : Polynomial (K[X])}
variable {L B δ k n q h a t : ℕ}

theorem planeSpecialize_mul (B : ℕ) (P Q : Polynomial (K[X])) :
    planeSpecialize B (P * Q) = planeSpecialize B P * planeSpecialize B Q := by
  simp only [planeSpecialize, eval_mul]

theorem planeSpecialize_dvd (B : ℕ) (hd : P ∣ Q) :
    planeSpecialize B P ∣ planeSpecialize B Q := by
  obtain ⟨R, rfl⟩ := hd
  exact ⟨planeSpecialize B R, planeSpecialize_mul B P R⟩

theorem planeSpecialize_natDegree (hB : L < B) (hP : ∀ j, (P.coeff j).natDegree ≤ L)
    (hp : P ≠ 0) :
    (planeSpecialize B P).natDegree = B * P.natDegree + P.leadingCoeff.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    have he := Nat.mod_add_div m B
    have hr := Nat.mod_lt m (Nat.zero_lt_of_lt hB)
    rw [← he, planeSpecialize_coeff hB hP _ _ hr]
    rcases lt_trichotomy (m / B) P.natDegree with hj | hj | hj
    · have hle := Nat.mul_le_mul_left B hj
      rw [Nat.mul_succ] at hle
      omega
    · rw [hj] at he ⊢
      exact coeff_eq_zero_of_natDegree_lt
        (show P.leadingCoeff.natDegree < m % B by omega)
    · rw [coeff_eq_zero_of_natDegree_lt hj, coeff_zero]
  · rw [add_comm, planeSpecialize_coeff hB hP _ P.leadingCoeff.natDegree
      ((hP P.natDegree).trans_lt hB)]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)

/-- Commuting the truncation in the second variable with specialization
allows any shift that still fits in the preceding gap. -/
theorem planeSpecialize_cut (hP : ∀ j, (P.coeff j).natDegree ≤ L)
    (hk : 0 < k) (hδ : δ + L < B) :
    X ^ δ * planeSpecialize B (upperCut P k) = upperCut (planeSpecialize B P) (B*k - δ) := by
  have hB : L < B := by omega
  have hU : ∀ j, ((upperCut P k).coeff j).natDegree ≤ L := by
    intro j
    rw [upperCut_coeff]
    exact hP _
  have hmul := Nat.le_mul_of_pos_right B hk
  ext i
  rw [coeff_X_pow_mul', upperCut_coeff]
  split
  · rename_i hi
    have he := Nat.mod_add_div (i - δ) B
    have hr := Nat.mod_lt (i - δ) (Nat.zero_lt_of_lt hB)
    have hs : i + (B*k - δ) = (i - δ) % B + B * ((i - δ) / B + k) := by
      rw [Nat.mul_add]
      omega
    conv_lhs => rw [← he, planeSpecialize_coeff hB hU _ _ hr, upperCut_coeff]
    rw [hs, planeSpecialize_coeff hB hP _ _ hr]
  · rename_i hi
    have hs : i + (B*k - δ) = (B+i-δ) + B * (k-1) := by
      rw [Nat.mul_sub, mul_one]
      omega
    rw [hs, planeSpecialize_coeff hB hP _ _ (by omega)]
    exact (coeff_eq_zero_of_natDegree_lt ((hP _).trans_lt (by omega))).symm

theorem cyclicRow_cut (hB : B = q * t + a) (hP : ∀ j, (P.coeff j).natDegree ≤ L)
    (hn : n ≤ P.natDegree) (i : Fin n × Fin q × Fin h)
    (hs : i.2.2.val + i.2.1.val * t + L < B) :
    planeSpecialize t (cyclicRow a P i) =
      upperCut (planeSpecialize B P)
        (B * (P.natDegree - i.1.val) - (i.2.2.val + i.2.1.val * t)) := by
  rw [cyclicRow, planeSpecialize_coverRow hB]
  exact planeSpecialize_cut hP (Nat.sub_pos_of_lt (i.1.isLt.trans_le hn)) hs

end Schinzel
