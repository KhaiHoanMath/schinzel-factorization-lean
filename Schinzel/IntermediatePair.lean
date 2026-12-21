module

public import Schinzel.TransferRelations
public import Mathlib.Data.Int.GCD

@[expose] public section

/-!
# An integral change of coordinates for a pair

Reduce the first Bézout coefficient modulo the second entry. The same
polynomial bound then holds for the transformation and its inverse.
-/

namespace Schinzel
open Matrix
open scoped Matrix

variable {n s r A B : ℕ}

lemma entryBound.weaken {V : Rect n r} (hV : entryBound A V) (h : A ≤ B) :
    entryBound B V := fun i j => (hV i j).trans h

lemma entryBound.identity (hA : 1 ≤ A) : entryBound A (1 : Mat n) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp [hA]

lemma entryBound.product {V : Rect n s} {W : Rect s r}
    (hV : entryBound A V) (hW : entryBound B W) :
    entryBound (s*A*B) (V*W) := by
  intro i j
  rw [mul_assoc]
  exact dotProduct_bound (hV i) (fun k => hW k j)

namespace Intermediate

/-- The pair (a,b) becomes (c,0) after right multiplication by
the matrix with rows (p,r), (q,s) and determinant one. -/
theorem bezout_pair {a b : ℤ} (hA : 2 ≤ A) (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ A) :
    ∃ c p q r s : ℤ, c.natAbs ≤ A ∧ p.natAbs ≤ A^3 ∧ q.natAbs ≤ A^3 ∧
      r.natAbs ≤ A^3 ∧ s.natAbs ≤ A^3 ∧
      a*p+b*q = c ∧ a*r+b*s = 0 ∧ p*s-r*q = 1 := by
  have hpow : A ≤ A^3 := Nat.le_self_pow (by decide) _
  by_cases hb₀ : b = 0
  · subst b
    refine ⟨a,1,0,0,1,ha,?_⟩
    simp [show 1 ≤ A^3 by omega]
  let c : ℤ := Int.gcd a b
  have hc : c.natAbs ≤ A := (Int.natAbs_le_of_dvd_ne_zero (Int.gcd_dvd_right a b) hb₀).trans hb
  have hc₀ : c ≠ 0 := by
    intro h
    have hd : c ∣ b := Int.gcd_dvd_right a b
    exact hb₀ (zero_dvd_iff.mp (h ▸ hd))
  let p := Int.gcdA a b % b
  let q := Int.gcdB a b + a * (Int.gcdA a b / b)
  have hp : p.natAbs ≤ A := by
    have h₀ : 0 ≤ p := Int.emod_nonneg _ hb₀
    have h₁ : p < |b| := Int.emod_lt_abs _ hb₀
    rw [← Int.natCast_natAbs] at h₁
    omega
  have he : a*p+b*q = c := by
    unfold p q
    rw [show c = _ from Int.gcd_eq_gcd_ab a b]
    linear_combination a * Int.emod_add_mul_ediv (Int.gcdA a b) b
  have hq : q.natAbs ≤ A^3 := calc
    _ ≤ (b*q).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hb₀)
    _ = (c - a*p).natAbs := by rw [← he, add_sub_cancel_left]
    _ ≤ c.natAbs + (a*p).natAbs := Int.natAbs_sub_le _ _
    _ ≤ A + A*A := by rw [Int.natAbs_mul]; exact Nat.add_le_add hc (Nat.mul_le_mul ha hp)
    _ ≤ A^3 := by
      have hg := Nat.mul_le_mul_right (A*A) hA
      have hh := Nat.le_mul_of_pos_left A (by omega : 0 < A)
      rw [pow_succ', sq]
      omega
  refine ⟨c,p,q,-(b/c),a/c,hc,hp.trans hpow,hq,?_,?_,he,?_,?_⟩
  · rw [Int.natAbs_neg]
    exact (Int.natAbs_ediv_le_natAbs b c).trans (hb.trans hpow)
  · exact (Int.natAbs_ediv_le_natAbs a c).trans (ha.trans hpow)
  · apply mul_left_cancel₀ hc₀
    have hbc : c*(b/c) = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
    have hac : c*(a/c) = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
    linear_combination -a*hbc+b*hac
  · apply mul_left_cancel₀ hc₀
    have hbc : c*(b/c) = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
    have hac : c*(a/c) = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
    linear_combination q*hbc+p*hac+he

end Intermediate
end Schinzel
