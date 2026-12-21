module

public import Schinzel.TransferRelations
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Simultaneous integral approximation to an exponent vector

Use the quotient of each scaled coordinate modulo the subdivision
parameter as its colour. Matching colours give a common denominator
bounded by the number of colours. The coordinate of maximum modulus
determines the exact sup norm of the approximating vector.
-/

namespace Schinzel
namespace SectionLift

variable {s A D : ℕ}

private def colour (x : ℤ) (A D : ℕ) (hD : 0 < D) : Fin D :=
  ⟨((x / (A : ℤ)) % (D:ℤ)).toNat, by
    have := Int.emod_lt_of_pos (x / (A : ℤ)) (Int.natCast_pos.mpr hD)
    omega⟩

private theorem same_colour {x y : ℤ} (hA : 0 < A) (hD : 0 < D)
    (h : colour x A D hD = colour y A D hD) :
    ∃ c : ℤ, |x - y - (D:ℤ) * A * c| < A := by
  let c := x / (A:ℤ) / D - y / (A:ℤ) / D
  have hD' := Int.natCast_pos.mpr hD
  have hA' := Int.natCast_pos.mpr hA
  have he : (x / (A:ℤ)) % D = (y / (A:ℤ)) % D := by
    have he := congrArg (fun k : Fin D => (k.val:ℤ)) h
    simpa only [colour, Int.toNat_of_nonneg (Int.emod_nonneg _ hD'.ne')] using he
  have div_sub (u v : ℤ) : v * (u / v) = u - u % v :=
    eq_sub_of_add_eq (Int.mul_ediv_add_emod u v)
  have hc : x / (A:ℤ) - y / (A:ℤ) = D * c := by
    unfold c
    rw [mul_sub, div_sub, div_sub, he]
    ring
  have hxy : x - y - (D:ℤ)*A*c = x % A - y % A := by
    rw [mul_comm (D:ℤ), mul_assoc, ← hc, mul_sub,
      div_sub, div_sub]
    ring
  refine ⟨c, ?_⟩
  rw [hxy,abs_lt]
  have := Int.emod_nonneg x hA'.ne'
  have := Int.emod_nonneg y hA'.ne'
  have := Int.emod_lt_of_pos x hA'
  have := Int.emod_lt_of_pos y hA'
  omega

private theorem approx_radius {w c : Vec s} (hs : 0 < s) (hA : radius w = A) {m : ℕ}
    (he : ∀ i, ((m:ℤ)*w i - (A:ℤ)*c i).natAbs < A) :
    radius c = m := by
  have h (i : Fin s) :
      |(m:ℤ)*(w i).natAbs - (A:ℤ)*(c i).natAbs| < A := by
    have hlt : |(m:ℤ)*w i - (A:ℤ)*c i| < A := by
      rw [← Int.natCast_natAbs]; exact_mod_cast he i
    convert (abs_abs_sub_abs_le _ _).trans_lt hlt using 1
    simp [abs_mul]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    by_contra! hh
    have hi := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.succ_le_of_lt hh))
      (Int.natCast_nonneg A)
    have hj := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ((inBox_radius w i).trans hA.le))
      (Int.natCast_nonneg m)
    rw [Nat.cast_succ] at hi
    linarith only [(abs_lt.mp (h i)).1, hi, hj]
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ
      (show (Finset.univ : Finset (Fin s)).Nonempty from ⟨⟨0,hs⟩,Finset.mem_univ _⟩)
      (fun i => (w i).natAbs)
    change radius w = (w i).natAbs at hi
    apply le_trans _ (inBox_radius c i)
    have hi' := h i
    rw [← hi, hA] at hi'
    by_contra! hh
    have hj := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.succ_le_of_lt hh))
      (Int.natCast_nonneg A)
    rw [Nat.cast_succ] at hj
    linarith only [(abs_lt.mp hi').2, hj]

theorem simultaneous_dirichlet (w : Vec s) (hs : 0 < s) (ha : 0 < radius w) (hD : 0 < D) :
    ∃ c : Vec s, 0 < radius c ∧ radius c ≤ D^s ∧
      ∀ i, ((radius c:ℤ)*w i - (radius w:ℤ)*c i).natAbs * D < radius w := by
  let f (k : Fin (D^s+1)) (i : Fin s) := colour ((D:ℤ)*k.val*w i) (radius w) D hD
  obtain ⟨x,y,hxy,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]; omega)
  obtain ⟨x,y,hxy,e⟩ : ∃ x y : Fin (D^s+1), y.val < x.val ∧ f x = f y := by
    rcases lt_or_gt_of_ne hxy with h|h
    · exact ⟨y,x,h,e.symm⟩
    · exact ⟨x,y,h,e⟩
  choose c hc using fun i => same_colour ha hD (congrFun e i)
  let m := x.val - y.val
  have he (i : Fin s) : ((m:ℤ)*w i - (radius w:ℤ)*c i).natAbs * D < radius w := by
    have h : |((m:ℤ)*w i - (radius w:ℤ)*c i) * D| < radius w := by
      unfold m
      rw [Nat.cast_sub hxy.le]
      convert hc i using 2
      ring
    rw [← Int.natCast_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at h
    exact_mod_cast h
  refine ⟨c,?_⟩
  have hm := approx_radius (w := w) (c := c) (m := m) hs rfl
    (fun i => lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hD) (he i))
  rw [hm]
  exact ⟨Nat.sub_pos_of_lt hxy, by unfold m; omega, he⟩

end SectionLift
end Schinzel
