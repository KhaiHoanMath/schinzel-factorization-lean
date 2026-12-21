module

public import Schinzel.BoxUpper
public import Schinzel.BoxEstimate

@[expose] public section

/-!
# A linear dimension bound in three variables

The two equations give a bound for B times the image dimension in terms
of a boundary layer of a three-dimensional box. Its size is quadratic
in B. Taking B one larger than the requested radius also covers radius
zero and gives a uniform linear estimate.
-/

namespace Schinzel

universe u

/-- A codimension-two quotient of a Laurent polynomial ring in three
variables has at most linear growth, uniformly in the target algebra. -/
theorem curve_dimension {K : Type*} [Field K] {F G : Laurent K 3}
    (hF : Irreducible F) (hg : ¬ F ∣ G) :
    ∃ C : ℕ, 0 < C ∧ ∀ (E : Type u) [CommRing E] [Algebra K E]
      (φ : Laurent K 3 →ₐ[K] E), φ F = 0 → φ G = 0 →
      ∀ B : ℕ, imageDim φ B ≤ C * (B + 1) := by
  obtain ⟨b, hb⟩ := exists_window F
  obtain ⟨c, hc⟩ := exists_window G
  let A := b + c + 1
  have hA : 0 < A := Nat.succ_pos _
  have h₁ : F ∈ window K 3 A := window_mono (show b ≤ A by unfold A; omega) hb
  have h₂ : G ∈ window K 3 A := window_mono (show c ≤ A by unfold A; omega) hc
  refine ⟨2 * A * 3 * (6 * A + 1)^2,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hA) (by decide))
      (Nat.pow_pos (Nat.succ_pos _)), ?_⟩
  intro E _ _ φ hfφ hgφ B
  let m := B + 1
  have hm : 0 < m := Nat.succ_pos _
  let U := 2 * (2 * A * m) + 1
  have h := imageDim_bound hF hg h₁ h₂ hfφ hgφ m
  have hboundary : imageDim φ (A * m) * m ≤ 2 * A * 3 * (U + 2 * A)^2 := by
    have he : 2 * (2 * A * m + A) + 1 = U + 2 * A := by unfold U; ring
    rw [he] at h
    apply Nat.le_of_add_le_add_right (b := U^3)
    exact h.trans ((box_boundary_le U (2 * A) 2).trans_eq (Nat.add_comm _ _))
  have hu : U + 2 * A ≤ (6 * A + 1) * m := by
    calc
      _ = 4 * A * m + (2 * A + 1) := by unfold U; ring
      _ ≤ 4 * A * m + (2 * A + 1) * m :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hm) _
      _ = _ := by ring
  have hB : B ≤ A * m := (Nat.le_succ B).trans (Nat.le_mul_of_pos_left _ hA)
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    imageDim φ B * m ≤ imageDim φ (A * m) * m :=
      Nat.mul_le_mul_right _ (imageDim_mono φ hB)
    _ ≤ 2 * A * 3 * (U + 2 * A)^2 := hboundary
    _ ≤ 2 * A * 3 * ((6 * A + 1) * m)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
    _ = _ := by unfold m; ring

end Schinzel
