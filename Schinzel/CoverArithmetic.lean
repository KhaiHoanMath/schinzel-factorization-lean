module

public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The row budget on a cyclic cover

The subtraction in the row count is truncated at zero. The budget for
the resultant is only needed when the count is positive. The bound
for the supplementary rows holds even when all rows are supplementary.
-/

namespace Schinzel

variable {d n q h L a : ℕ}

theorem cover_budget (hn : 0 < n) (hq : 0 < q) (ha : a < q) (hh : 0 < h)
    (he : h = d / (n*q) - 4*(L+q+1)) :
    n * (q * (h-1+L) + a * (q-1)) + L * (n*q-1) < d := by
  have hdiv : h + 4 * (L + q + 1) = d / (n*q) := by omega
  calc
    _ ≤ n * (q * (h+L) + q*q) + L * (n*q) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sub_le ..) _))
        (Nat.mul_le_mul ha.le (Nat.sub_le ..)))) (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    _ < n * (q * (h+L) + q*q) + L * (n*q) + n*q * (2*L+3*q+4) :=
      Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos hn hq) (by omega))
    _ = n*q * (h + 4*(L+q+1)) := by ring
    _ ≤ d := by rw [hdiv]; exact Nat.mul_div_le d _

theorem cover_supplement (hn : 0 < n) (hq : 0 < q)
    (he : h = d / (n*q) - 4*(L+q+1)) :
    d - n*q*h ≤ n*q * (4*(L+q+1)+1) := by
  have hdiv : d / (n*q) ≤ 4*(L+q+1) + h := by omega
  rw [Nat.sub_le_iff_le_add, ← Nat.left_distrib]
  calc
    d ≤ (d / (n*q) + 1) * (n*q) :=
      ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hq)).mp (Nat.lt_succ_self _)).le
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)

theorem cover_count (he : h = d / (n*q) - 4*(L+q+1)) :
    n*q*h ≤ d :=
  (Nat.mul_le_mul_left _ (he.trans_le (Nat.sub_le ..))).trans (Nat.mul_div_le d _)

/-- Every row shift remains inside the gap between consecutive blocks.
Consequently the complementary expression for the row uses only
negative powers at the specialization. -/
theorem cover_shift {B t b l : ℕ} (hn : 0 < n) (hq : 0 < q) (ha : a < q)
    (he : h = d / (n*q) - 4*(L+q+1)) (hB : B = q*t+a) (hd : d ≤ n*B+L)
    (hb : b < q) (hl : l < h) : l + b*t + L < B := by
  have hnq := Nat.mul_pos hn hq
  have hdiv : h + 4*(L+q+1) = d / (n*q) := by omega
  have hle : h + 4*(L+q+1) ≤ t+1+L := by
    apply Nat.le_of_mul_le_mul_left _ hnq
    calc
      _ ≤ d := by rw [hdiv]; exact Nat.mul_div_le d _
      _ ≤ n*B + L := hd
      _ ≤ n*(q*t + q) + n*q*L := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
        (Nat.le_mul_of_pos_left L hnq)
      _ = n*q*(t+1+L) := by ring
  calc
    _ < b*t+t := by omega
    _ = (b+1)*t := (Nat.succ_mul b t).symm
    _ ≤ q*t := Nat.mul_le_mul_right _ hb
    _ ≤ B := by omega

end Schinzel
