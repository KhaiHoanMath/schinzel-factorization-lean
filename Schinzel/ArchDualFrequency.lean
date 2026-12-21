module

public import Schinzel.ArchDualSplit

@[expose] public section

/-!
# Bounded transverse frequencies from complementary minors

The projected column multiplied by the omitted row length is the
quotient of an integral vector by a maximal coordinate of the line.
This gives a bound uniform in the direction of specialization.
-/

namespace Schinzel.Arch
open Finset Matrix
open scoped Matrix

variable {m : ℕ} {B C : Mat (m+1)} {p : Fin (m+1)} {N : ℕ}

def minorVector (B C : Mat (m+1)) (p : Fin (m+1)) (i : Fin m) : Vec (m+1) :=
  (radius (B i.succ):ℤ) • ((C p 0) • C.col i.succ - (C p i.succ) • C.col 0)

def minorConstant (m : ℕ) : ℕ := (m+1).factorial * 2^(m*(m-1)/2)

theorem minor_bound (h : B*C = 1) (p : Fin (m+1))
    (hb : (∏ j : Fin m, radius (B j.succ)) ≤ 2^(m*(m-1)/2)*N)
    (i : Fin m) : radius (minorVector B C p i) ≤ minorConstant m * N := by
  apply Finset.sup_le
  intro k _
  simp only [minorVector,Pi.smul_apply,Pi.sub_apply,Matrix.col_apply,smul_eq_mul,
    Int.natAbs_mul,Int.natAbs_natCast]
  rw [mul_comm (C p i.succ),mul_comm]
  refine (Intermediate.complement_bound h i p k).trans ?_
  rw [minorConstant,mul_assoc]
  exact Nat.mul_le_mul_left _ hb

theorem trans_eq (h : C p 0 ≠ 0) (B : Mat (m+1)) (i : Fin m) (v : Vec (m+1)) :
    (dualChart B C p i).trans (line (C.col 0)) v =
      (line (minorVector B C p i) v:ℂ) / (C p 0:ℂ) := by
  have he : line (minorVector B C p i) v =
      (radius (B i.succ):ℤ) * (C p 0 * line (C.col i.succ) v -
        C p i.succ * line (C.col 0) v) := by
    change v ⬝ᵥ (minorVector B C p i) = _
    simp only [minorVector,dotProduct_smul,dotProduct_sub,smul_eq_mul]
    rfl
  have hp : (C p 0:ℂ) ≠ 0 := Int.cast_ne_zero.mpr h
  simp only [he,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Chart.trans,dualChart]
  field_simp
  ring

theorem frequency_bound (h : B*C = 1) (hp : (C p 0).natAbs = N) (hN : 0 < N)
    (hb : (∏ j : Fin m, radius (B j.succ)) ≤ 2^(m*(m-1)/2)*N)
    (i : Fin m) {F : Laurent ℚ (m+1)} {v : Vec (m+1)} (hv : v ∈ F.coeff.support) :
    ‖(dualChart B C p i).trans (line (C.col 0)) v‖ ≤ lineSize F * minorConstant m := by
  have hn : C p 0 ≠ 0 := by omega
  rw [trans_eq hn,norm_div,cast_norm_natAbs,cast_norm_natAbs,hp,
    div_le_iff₀ (Nat.cast_pos.mpr hN),mul_assoc,← Nat.cast_mul]
  exact (exponent_bound _ _ hv).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (minor_bound h p hb i)) (lineSize_nonneg F))

end Schinzel.Arch
