module

public import Schinzel.LiftSectionApprox

@[expose] public section

/-!
# Simultaneous avoidance on a short interval

If the q-th cover produces a short relation v, that relation fixes
B - (B mod q) exactly. Therefore v and the residue determine B.
Counting pairs works for every interval of the requisite length.
-/

namespace Schinzel
namespace SectionLift

variable {s Q R : ℕ}

private theorem avoid_unique (w c v : Vec s) (hv : dotProduct v w ≠ 0)
    {x y b : ℕ}
    (hx : dotProduct v (w - (x:ℤ) • c + (b:ℤ) • c) = 0)
    (hy : dotProduct v (w - (y:ℤ) • c + (b:ℤ) • c) = 0) : x = y := by
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hx hy
  have hc : dotProduct v c ≠ 0 := by
    intro he
    simp [he, hv] at hx
  apply Int.ofNat_inj.mp
  apply mul_right_cancel₀ hc
  linear_combination hy - hx

/-- An interval of Q(2R+1)^s + 1 consecutive candidates always suffices. -/
theorem avoid_short (w c : Vec s) (hw : NoShortRelation R w) (Z Q : ℕ) :
    ∃ B : ℕ, Z ≤ B ∧ B ≤ Z + Q*(2*R+1)^s ∧
      ∀ q : ℕ, 0 < q → q ≤ Q →
        NoShortRelation R (w - (B:ℤ) • c + ((B%q : ℕ):ℤ) • c) := by
  classical
  let M := Q*(2*R+1)^s
  let W := Fin (M+1)
  let pair := Fin Q × ↥(shortNormals s R)
  let bad (j : W) (x : pair) :=
    x.2.val ≠ 0 ∧ dotProduct x.2.val
      (w - ((Z + j.val : ℕ):ℤ) • c + (x.1.val:ℤ) • c) = 0
  by_contra hh
  have hall (j : W) : ∃ x : pair, bad j x := by
    by_contra! h
    refine hh ⟨Z+j.val,Nat.le_add_right _ _,Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) _,?_⟩
    intro q hq hQ v hv hb he
    let r : Fin Q := ⟨(Z+j.val)%q, (Nat.mod_lt _ hq).trans_le hQ⟩
    exact h (r,⟨v,mem_shortNormals.mpr hb⟩) ⟨hv,he⟩
  choose f hf using hall
  have hcard : Fintype.card pair < Fintype.card W := by
    simp [pair, W, M, card_shortNormals]
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hi := hf i
  rw [he] at hi
  have hv := hw _ hi.1 (mem_shortNormals.mp (f j).2.property)
  exact hij (Fin.ext (Nat.add_left_cancel (avoid_unique w c _ hv hi.2 (hf j).2)))

end SectionLift
end Schinzel
