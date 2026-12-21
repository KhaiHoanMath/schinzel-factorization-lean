module

public import Schinzel.CommonHeight

@[expose] public section

/-!
# Common factors have superpolynomial degree in the relation bound

Fix two Laurent polynomials over a number field, the first irreducible
and not dividing the second. When the shortest relation exceeds D,
a nontorsion irreducible common factor has degree greater than any
prescribed power of D, once D is large enough.
-/

namespace Schinzel
open scoped Polynomial
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {F G : Laurent K n}

/-- No rank hypothesis on either support is required. -/
theorem power_common (hi : Irreducible F) (hg : ¬ F ∣ G) (k : ℕ) :
    ∃ N : ℕ, ∀ (D : ℕ), N ≤ D → ∀ (a : Vec n), NoShortRelation D a →
      ∀ (p : K[X]), Irreducible p → p.coeff 0 ≠ 0 → RankOne.NonTorsion p →
      p.toLaurent ∣ spec a F → p.toLaurent ∣ spec a G → D ^ k < p.natDegree := by
  obtain ⟨C, hc, H⟩ := common_short_relation hi hg (6 * k)
  obtain ⟨A, ha, hr⟩ := round_exponent 6 0 (by decide)
  refine ⟨(A * C) ^ 6, ?_⟩
  intro D hD a ha' p hp h0 ht hf hd
  have hpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  obtain ⟨x, _, hl, hu⟩ := hr D hpos
  have hx : A * C ≤ x := le_of_not_gt fun h =>
    (Nat.pow_lt_pow_left h (by decide : 6 ≠ 0)).not_ge (hD.trans hl)
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hle : C * x ^ 5 ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      A * (C * x ^ 5) = A * C * x ^ 5 := (mul_assoc ..).symm
      _ ≤ x * x ^ 5 := Nat.mul_le_mul_right _ hx
      _ = x ^ 6 := (pow_succ' ..).symm
      _ ≤ A * D := hu
  have hshort : NoShortRelation (C * x ^ 5) a :=
    fun v hv h => ha' v hv (fun i => (h i).trans hle)
  apply lt_of_le_of_lt _ (H x hx' a hshort p hp h0 ht hf hd)
  rw [pow_mul]
  exact Nat.pow_le_pow_left hl k

end Schinzel
