module

public import Schinzel.GridCover
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section

/-!
# Frequency ranges on a cyclic grid

All frequencies are residues, including those near the right endpoint.
-/

namespace Schinzel.Grid
open Finset
variable {B Q q P j b : ℕ} [NeZero B]

def radius (x : ZMod B) : ℕ := x.valMinAbs.natAbs

omit [NeZero B] in
theorem radius_eq_zero (x : ZMod B) : radius x = 0 ↔ x = 0 := by simp [radius]

omit [NeZero B] in
theorem radius_nat {a : ℕ} (ha : a ≤ B / 2) : radius (a : ZMod B) = a := by
  rw [radius, ZMod.valMinAbs_natCast_of_le_half ha, Int.natAbs_natCast]

theorem radius_nat_le (a : ℕ) : radius (a : ZMod B) ≤ a := by
  rw [radius, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]
  exact (min_le_left _ _).trans (Nat.mod_le ..)

omit [NeZero B] in
theorem radius_add (x y : ZMod B) : radius (x+y) ≤ radius x + radius y :=
  (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le ..)

omit [NeZero B] in
theorem radius_neg (x : ZMod B) : radius (-x) = radius x :=
  ZMod.natAbs_valMinAbs_neg x

omit [NeZero B] in
theorem radius_sub (x y : ZMod B) : radius (x - y) ≤ radius x + radius y := by
  simpa only [sub_eq_add_neg, radius_neg] using radius_add x (-y)

theorem radius_sub_cast (a b : ℕ) : radius ((a : ZMod B) - (b : ZMod B)) ≤ a - b + (b - a) := by
  rcases le_total a b with h|h
  · rw [← radius_neg, neg_sub, ← Nat.cast_sub h]
    exact (radius_nat_le _).trans (Nat.le_add_left ..)
  · rw [← Nat.cast_sub h]
    exact (radius_nat_le _).trans (Nat.le_add_right ..)

omit [NeZero B] in
theorem window_size (hq : 0 < q) (hj : j ∈ window B Q q) :
    0 < j ∧ j ≤ B / 2 ∧ B ≤ Q^2 * j ∧ 2 * q * j ≤ B := by
  obtain ⟨hj', hj₁, hj₂⟩ := mem_filter.mp hj
  have : 2*j ≤ B := (Nat.mul_le_mul_right _ (show 2 ≤ 2*q by omega)).trans hj₂
  exact ⟨(mem_Icc.mp hj').1, by omega, hj₁, hj₂⟩

omit [NeZero B] in
theorem window_inj (hq : 0 < q) :
    Set.InjOn (fun j : ℕ => (j : ZMod B)) (window B Q q) := by
  intro x hx y hy h
  rw [← radius_nat (window_size hq hx).2.1, ← radius_nat (window_size hq hy).2.1]
  exact congrArg radius h

omit [NeZero B] in
theorem window_shift (hq : 0 < q) (hQ : 0 < Q) (hP : 2*P*Q^2 ≤ B)
    (hj : j ∈ window B Q q) {l : ZMod B} (hl : radius l ≤ P) :
    0 < radius ((j : ZMod B) + l) ∧ radius ((j : ZMod B) + l) ≤ 2*j ∧
      q * radius ((j : ZMod B) + l) ≤ B := by
  obtain ⟨hp, hj', hw, hb⟩ := window_size hq hj
  have hle : 2*P ≤ j := Nat.le_of_mul_le_mul_right
    ((hP.trans hw).trans_eq (Nat.mul_comm _ _)) (by positivity)
  have ha := radius_add (j : ZMod B) l
  have hs := radius_sub ((j : ZMod B) + l) l
  rw [add_sub_cancel_right, radius_nat hj'] at hs
  rw [radius_nat hj'] at ha
  have hm : radius ((j : ZMod B) + l) ≤ 2*j := by omega
  exact ⟨by omega, hm, (Nat.mul_le_mul_left q hm).trans (by nlinarith only [hb])⟩

end Schinzel.Grid
