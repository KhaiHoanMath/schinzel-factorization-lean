module

public import Schinzel.ArchDualFrame

@[expose] public section

/-!
# A short integer direction annihilating all discarded rows

A pigeonhole argument gives a polynomial bound in the cutoff L
regardless of how many rows are discarded. For the application, L
is a power of log N, so the logarithm of the resulting bound is of
order log log N.
-/

namespace Schinzel.Arch
open Finset Matrix
open scoped Matrix

variable {m : ℕ}

def shortLimit (m L : ℕ) : ℕ := 2*((m+1)*L+1)^m

private theorem box_card (m L : ℕ) :
    let D := ((m+1)*L+1)^m
    (shortNormals m ((m+1)*(L*D))).card < (shortNormals (m+1) D).card := by
  intro D
  rw [card_shortNormals,card_shortNormals,pow_succ]
  have h : 2*((m+1)*(L*D))+1 ≤ (2*D+1)*((m+1)*L+1) := by
    nlinarith only [Nat.zero_le D,Nat.zero_le ((m+1)*L)]
  refine lt_of_le_of_lt (Nat.pow_le_pow_left h m) ?_
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_left (show D < 2*D+1 by omega) (by positivity)

theorem short_direction (B : Mat (m+1)) (I : Finset (Fin m)) (L : ℕ)
    (h : ∀ i ∉ I, radius (B i.succ) ≤ L) :
    ∃ e : Vec (m+1), line e ≠ 0 ∧ radius e ≤ shortLimit m L ∧
      ∀ i ∉ I, (B *ᵥ e) i.succ = 0 := by
  let D := ((m+1)*L+1)^m
  let f (x : Vec (m+1)) (i : Fin m) : ℤ := if i ∈ I then 0 else (B *ᵥ x) i.succ
  have hm : Set.MapsTo f (shortNormals (m+1) D) (shortNormals m ((m+1)*(L*D))) := by
    intro x hx
    apply mem_shortNormals.mpr
    intro i
    by_cases hi : i ∈ I
    · simp [f,hi]
    · rw [show f x i = (B *ᵥ x) i.succ by simp [f,hi]]
      exact dotProduct_bound (fun j => (inBox_radius (B i.succ) j).trans (h i hi))
        (mem_shortNormals.mp hx)
  obtain ⟨x,hx,y,hy,hne,heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (box_card m L) hm
  refine ⟨x-y,?_,?_,?_⟩
  · intro he
    apply hne
    funext j
    have hh := DFunLike.congr_fun he (Pi.single j 1)
    change Pi.single j (1:ℤ) ⬝ᵥ (x-y) = 0 at hh
    rw [single_one_dotProduct,Pi.sub_apply] at hh
    exact sub_eq_zero.mp hh
  · apply Finset.sup_le
    intro i _
    rw [Pi.sub_apply]
    exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add ((mem_shortNormals.mp hx) i)
      ((mem_shortNormals.mp hy) i)).trans_eq (two_mul D).symm)
  · intro i hi
    rw [mulVec_sub,Pi.sub_apply,sub_eq_zero]
    simpa only [f,ite_eq_right hi] using congrFun heq i

end Schinzel.Arch
