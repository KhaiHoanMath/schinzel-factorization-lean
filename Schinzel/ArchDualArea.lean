module

public import Schinzel.ArchShort

@[expose] public section

/-!
# Area saving from the omitted relation

Both rectangle side lengths are positive before multiplication by the
fixed support bound. The extra one in the critical-point count is
therefore absorbed in the same area estimate.
-/

namespace Schinzel.Arch
open Finset Matrix
open scoped Matrix

variable {m : ℕ} {B C : Mat (m+1)}

private theorem side_nonzero (h : B*C = 1) (i : Fin m) {v : Vec (m+1)} {s t : ℤ}
    (hu : C.col 0 = s • v) (hh : C.col i.succ = t • v) : False := by
  have h₁ := line_col B C i.succ 0
  have h₂ := line_col B C i.succ i.succ
  rw [h,Matrix.one_apply_ne (Fin.succ_ne_zero i),hu] at h₁
  rw [h,Matrix.one_apply_eq,hh] at h₂
  change B i.succ ⬝ᵥ (s • v) = 0 at h₁
  change B i.succ ⬝ᵥ (t • v) = 1 at h₂
  rw [dotProduct_smul,smul_eq_mul] at h₁ h₂
  have hs := (mul_eq_zero.mp h₁).resolve_right (right_ne_zero_of_mul (h₂.trans_ne one_ne_zero))
  rw [hs,zero_smul] at hu
  have he := line_col B C 0 0
  rw [h,Matrix.one_apply_eq,hu] at he
  change B 0 ⬝ᵥ (0 : Vec (m+1)) = 1 at he
  rw [dotProduct_zero] at he
  exact zero_ne_one he

def areaConstant (F : Laurent ℚ (m+1)) : ℕ :=
  (4*((m+1)*F.coeff.support.sup radius)+1)^2 * (2*minorConstant m)

theorem dual_area (h : B*C = 1)
    (hb : (∏ j : Fin m, radius (B j.succ)) ≤ 2^(m*(m-1)/2)*radius (C.col 0))
    (p : Fin (m+1)) (F : Laurent ℚ (m+1)) (i : Fin m) :
    ∃ P : Rectangle F.coeff.support (line (C.col 0)) (dualChart B C p i),
      P.area * radius (B i.succ) ≤ areaConstant F * radius (C.col 0) := by
  obtain ⟨b,c,s,t,k,l,hu,hh,hd,hs⟩ := reduced_omission h rfl hb i
  have hb₀ : 0 < radius b := by
    apply Intermediate.radius_pos_of_ne_zero
    intro he
    rw [he,smul_zero,zero_add] at hu hh
    exact side_nonzero h i hu hh
  have hc₀ : 0 < radius c := by
    apply Intermediate.radius_pos_of_ne_zero
    intro he
    rw [he,smul_zero,add_zero] at hu hh
    exact side_nonzero h i hu hh
  let D := (m+1) * F.coeff.support.sup radius
  let P : Rectangle F.coeff.support (line (C.col 0)) (dualChart B C p i) :=
    ⟨D*radius b,D*radius c,Critical.Chart.of_basis F _ _ _ _ s t k l hu hh
      (by simpa only [mul_comm t k] using hd)⟩
  have hside (x : ℕ) (hx : 0 < x) : 4*(D*x)+1 ≤ (4*D+1)*x := by
    rw [add_mul,one_mul,mul_assoc 4 D x]
    exact Nat.add_le_add_left hx _
  have harea : P.area ≤ (4*D+1)^2 * (radius b * radius c) := by
    refine (Nat.mul_le_mul (hside _ hb₀) (hside _ hc₀)).trans_eq ?_
    ring
  refine ⟨P,(Nat.mul_le_mul_right _ harea).trans ?_⟩
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ hs).trans_eq ?_
  unfold areaConstant minorConstant D
  ring

end Schinzel.Arch
