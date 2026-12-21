module

public import Schinzel.ArchDualFrequency

@[expose] public section

/-!
# Normalizing the dual columns

A shear of the completion leaves all relation rows unchanged and
reduces one entry of each dual column modulo the maximal coordinate
of the line. Complementary minors then bound the entire column.
-/

namespace Schinzel.Arch
open Finset Matrix
open scoped Matrix

variable {m : ℕ} {B C : Mat (m+1)} {p : Fin (m+1)} {N : ℕ}

theorem normalize_columns (h : B*C = 1) (hp : C p 0 ≠ 0) :
    ∃ B' C' : Mat (m+1), B'*C' = 1 ∧ C'.col 0 = C.col 0 ∧
      (∀ i : Fin m, B' i.succ = B i.succ) ∧
      ∀ i : Fin m, (C' p i.succ).natAbs ≤ (C p 0).natAbs := by
  classical
  let k (j : Fin (m+1)) := if j = 0 then (0:ℤ) else C p j / C p 0
  let T : Mat (m+1) := Matrix.of fun i j => if i = 0 then k j else 0
  have hT : T*T = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine sum_eq_zero fun l _ => ?_
    by_cases hl : l = 0 <;> simp [T,k,hl]
  have he : (1+T)*(1-T) = 1 := by
    rw [mul_sub,mul_one,add_mul,one_mul,hT,add_zero,add_sub_cancel_right]
  refine ⟨(1+T)*B,C*(1-T),?_,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc (1+T),h,mul_one,he]
  · ext i
    simp [mul_sub,Matrix.mul_apply,T,k]
  · intro i
    funext j
    rw [add_mul,one_mul]
    simp [Matrix.mul_apply,T]
  · intro i
    have he' : (C*(1-T)) p i.succ = C p i.succ % C p 0 := by
      rw [mul_sub,mul_one,Matrix.sub_apply,Matrix.mul_apply,Int.emod_def]
      simp [T,k]
    rw [he']
    have h₁ := Int.emod_lt_abs (C p i.succ) hp
    have h₂ := Int.emod_nonneg (C p i.succ) hp
    rw [← Int.ofNat_le,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg h₂]
    exact h₁.le

theorem width_bound (h : B*C = 1)
    (hb : (∏ j : Fin m, radius (B j.succ)) ≤ 2^(m*(m-1)/2)*N)
    (i : Fin m) : radius (B i.succ) ≤ 2^(m*(m-1)/2)*N := by
  apply le_trans _ hb
  simpa only using (Finset.single_le_prod (s := Finset.univ)
    (f := fun j : Fin m => radius (B j.succ))
    (fun j _ => row_pos h _) (mem_univ i))

end Schinzel.Arch
