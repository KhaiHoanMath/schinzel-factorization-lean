module

public import Schinzel.ArchDual

@[expose] public section

/-!
# Coefficients in the transverse decomposition
-/

namespace Schinzel.Arch
open Finset Matrix
open scoped Matrix

variable {m : ℕ} {B C : Mat (m+1)} {p : Fin (m+1)} {N : ℕ}

noncomputable def dualWeight (B : Mat (m+1)) (e : Vec (m+1)) (i : Fin m) : ℂ :=
  ((B *ᵥ e) i.succ:ℂ) / (radius (B i.succ):ℂ)

noncomputable def horizontalWeight (C : Mat (m+1)) (p : Fin (m+1))
    (e : Vec (m+1)) (N : ℕ) : ℂ := (e p:ℂ) * N / (C p 0:ℂ)

theorem dual_split (h : B*C = 1) (hp : C p 0 ≠ 0) (hN : N ≠ 0)
    (e v : Vec (m+1)) (I : Finset (Fin m)) (hI : ∀ i ∉ I, (B *ᵥ e) i.succ = 0) :
    (line e v:ℂ) =
      horizontalWeight C p e N * freq (line (C.col 0)) N v +
        ∑ i ∈ I, dualWeight B e i * (dualChart B C p i).trans (line (C.col 0)) v := by
  have hp' : (C p 0:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hN' : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have he := congrArg (fun z : ℤ => (z:ℂ)) (dual_expansion h p e v)
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sum,Int.cast_sub] at he
  have heq : (∑ i ∈ I, dualWeight B e i * (dualChart B C p i).trans (line (C.col 0)) v) =
      ∑ i : Fin m, dualWeight B e i * (dualChart B C p i).trans (line (C.col 0)) v := by
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    rw [dualWeight,hI i hi,Int.cast_zero,zero_div,zero_mul]
  apply mul_right_cancel₀ hp'
  rw [he,heq,add_mul,sum_mul]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl (fun i _ => ?_))
  · rw [horizontalWeight,freq,Complex.ofReal_natCast]
    field_simp
  · have hr : (radius (B i.succ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (row_pos h _).ne'
    simp only [dualWeight,Chart.trans,dualChart]
    field_simp
    ring

theorem cast_norm_natAbs (k : ℤ) : ‖(k:ℂ)‖ = (k.natAbs:ℝ) := by
  rw [Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem dual_weight_bound (h : B*C = 1) (e : Vec (m+1)) (i : Fin m) :
    ‖dualWeight B e i‖ ≤ (m+1:ℕ) * (radius e:ℝ) := by
  have hr : 0 < (radius (B i.succ):ℝ) := Nat.cast_pos.mpr (row_pos h _)
  rw [dualWeight,norm_div,cast_norm_natAbs,Complex.norm_natCast,div_le_iff₀ hr]
  have h₁ := dotProduct_bound (inBox_radius (B i.succ)) (inBox_radius e)
  have h₂ : ((B *ᵥ e) i.succ).natAbs ≤ (m+1)*radius e * radius (B i.succ) :=
    h₁.trans_eq (by ring)
  exact_mod_cast h₂

theorem horizontal_weight_bound (hp : (C p 0).natAbs = N) (hN : 0 < N)
    (e : Vec (m+1)) : ‖horizontalWeight C p e N‖ ≤ radius e := by
  rw [horizontalWeight,norm_div,norm_mul,cast_norm_natAbs,cast_norm_natAbs,
    Complex.norm_natCast,hp,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  exact_mod_cast inBox_radius e p

theorem weight_bound (h : B*C = 1) (hp : (C p 0).natAbs = N) (hN : 0 < N)
    (e : Vec (m+1)) (I : Finset (Fin m)) :
    ‖horizontalWeight C p e N‖ + (∑ i ∈ I, ‖dualWeight B e i‖) ≤
      (1 + m * ((m+1:ℕ):ℝ)) * radius e := by
  rw [add_mul,one_mul,mul_assoc]
  refine add_le_add (horizontal_weight_bound hp hN e) ?_
  have hcard : (I.card:ℝ) ≤ m := by exact_mod_cast (card_le_univ I).trans_eq (Fintype.card_fin _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => dual_weight_bound h _ _

end Schinzel.Arch
