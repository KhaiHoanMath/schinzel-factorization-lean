module

public import Schinzel.IntermediateProjection

@[expose] public section

/-!
# Lifting a basis from the projection

Subtracting a nearest multiple of the first column bounds the pivot
of every lift by half the pivot of that column. Minimality of the
first length turns the resulting additive error into a factor two.
-/

namespace Schinzel.Intermediate
open Matrix
open scoped Matrix

variable {n r : ℕ}

lemma nearest_multiple {d : ℤ} (hd : d ≠ 0) (x : ℤ) :
    ∃ t : ℤ, 2*(d*t+x).natAbs ≤ d.natAbs := by
  have h₁ := Int.emod_nonneg x hd
  have h₂ := Int.emod_lt_abs x hd
  rw [← Int.natCast_natAbs] at h₂
  have he := Int.emod_add_mul_ediv x d
  by_cases h : 2*(x%d) ≤ (d.natAbs : ℤ)
  · refine ⟨-(x/d),?_⟩
    rw [mul_neg]
    omega
  rcases lt_or_gt_of_ne hd with h'|h'
  · refine ⟨-(x/d)+1,?_⟩
    rw [mul_add,mul_neg,mul_one]
    omega
  refine ⟨-(x/d)-1,?_⟩
  rw [mul_sub,mul_neg,mul_one]
  omega

lemma lift_estimate {v y : Vec n} {k : Fin n}
    (hk : (v k).natAbs = radius v) (hy : radius v ≤ radius y)
    (hp : 2*(y k).natAbs ≤ radius v) :
    radius v * radius y ≤ 2 * radius (v k • y - y k • v) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨k,Finset.mem_univ _⟩
    (fun j => (y j).natAbs)
  have he : radius v * radius y = (v k * y i).natAbs := by
    rw [Int.natAbs_mul,hk]
    exact congrArg (radius v * ·) hi
  have hh : 2*(y k * v i).natAbs ≤ radius v * radius y := by
    rw [Int.natAbs_mul,← mul_assoc]
    exact Nat.mul_le_mul hp ((inBox_radius v i).trans hy)
  have ht := Int.natAbs_add_le (v k * y i - y k * v i) (y k * v i)
  rw [sub_add_cancel] at ht
  have hb := inBox_radius (v k • y - y k • v) i
  rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hb
  omega

lemma project_lift (P : Rect n (r+1)) (k : Fin n) (t : Vec r) (Q : Mat r) (j : Fin r) :
    P k 0 • (P * shear t Q).col j.succ - (P * shear t Q) k j.succ • P.col 0 =
      (project P k * Q).col j := by
  funext i
  rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    Matrix.col_apply,shear_rest,shear_rest,Matrix.col_apply]
  change _ = (project P k *ᵥ Q.col j) i
  rw [project_apply]
  change _ = P k 0 * (rest P * Q) i j - P i 0 * (rest P * Q) k j
  ring

def lengths (P : Rect n r) := ∏ j, radius (P.col j)

lemma lift_product {P : Rect n (r+1)} {k : Fin n} {Q : Mat r}
    (h : Shortest P) (hk : (P k 0).natAbs = radius (P.col 0))
    (hd : P k 0 ≠ 0) (hq : IsUnit Q) :
    ∃ t : Vec r, (P k 0).natAbs^r * lengths (P * shear t Q) ≤
      (P k 0).natAbs * (2^r * lengths (project P k * Q)) := by
  choose t ht using fun j => nearest_multiple hd ((rest P * Q) k j)
  have hcol (j : Fin r) : (P k 0).natAbs * radius ((P * shear t Q).col j.succ) ≤
      2 * radius ((project P k * Q).col j) := by
    have hne : (shear t Q).col j.succ ≠ 0 := col_ne_zero
      (Matrix.mulVec_injective_of_isUnit (shear_unit t hq)) _
    have hy : radius (P.col 0) ≤ radius ((P * shear t Q).col j.succ) := h _ hne
    have hp : 2 * ((P * shear t Q) k j.succ).natAbs ≤ radius (P.col 0) := by
      rw [shear_rest,← hk]
      exact ht j
    rw [← project_lift P k t Q j,hk]
    exact lift_estimate (k := k) hk hy hp
  have hprod := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hcol i)
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin] at hprod
  refine ⟨t,?_⟩
  unfold lengths
  rw [Fin.prod_univ_succ,shear_first,← hk,mul_left_comm]
  exact Nat.mul_le_mul_left _ hprod

end Schinzel.Intermediate
